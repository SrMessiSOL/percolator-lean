#!/usr/bin/env python3
"""Check LP launch and recovery against pinned MetaDAO Rust in signed LiteSVM calls.

python3 -B scripts/compare_lp.py /path/to/MetaDAO/programs --build build

Requires rustc, solders==0.29.0 and futarchy_lp.so. Rust swaps supply intermediate
ledger fixtures for recovery. This does not test trading, proposal admission,
oracle updates, winner selection or Squads execution against the ELF.
"""
import argparse
import os
import random
import subprocess
import tempfile
from pathlib import Path


REV = "9736d016c3d1ee39560d8aee6a1148769f3e2e3a"
HEADER = """
#![allow(unused_variables)]
type Result<T> = std::result::Result<T, ()>;
struct Clock { unix_timestamp: i64 }
impl Clock { fn get() -> Result<Self> { Ok(Self { unix_timestamp: 0 }) } }
#[derive(Clone, Debug)] pub struct TwapOracle;
impl TwapOracle { fn new(_: i64, _: u128, _: u128, _: u32) -> Self { Self } }
impl Pool { fn update_twap(&mut self, _: i64) -> Result<()> { Ok(()) } }
macro_rules! require_gt { ($l:expr,$r:expr,$e:expr) => { if $l <= $r { return Err(()) } }; }
macro_rules! require_gte { ($l:expr,$r:expr $(,$e:expr)?) => { if $l < $r { return Err(()) } }; }
macro_rules! require_eq { ($l:expr,$r:expr $(,$e:expr)?) => { assert_eq!($l,$r) }; }
macro_rules! require_neq { ($l:expr,$r:expr $(,$e:expr)?) => { assert_ne!($l,$r) }; }
macro_rules! msg { ($($t:tt)*) => {}; }
struct Amm { state: PoolState }
struct Dao {
    amm: Amm, min_base_futarchic_liquidity: u64, min_quote_futarchic_liquidity: u64,
    twap_initial_observation: u128, twap_max_observation_change_per_update: u128,
}
struct Params { twap_start_delay_seconds: u32 }
#[derive(PartialEq)] enum ProposalState { Passed, Failed }
"""
SETUP = """
fn emit(p: &Pool) {
    print!("{} {} {} {} ", p.base_reserves, p.quote_reserves,
           p.base_protocol_fee_balance, p.quote_protocol_fee_balance);
}
fn run(v: &[u64]) -> Result<()> {
    let mut spot = Pool { base_reserves: v[0], quote_reserves: v[1],
        base_protocol_fee_balance: v[2], quote_protocol_fee_balance: v[3], oracle: TwapOracle };
    let mut dao = Dao { amm: Amm { state: PoolState::Spot { spot: spot.clone() } },
        min_base_futarchic_liquidity: v[4], min_quote_futarchic_liquidity: v[5],
        twap_initial_observation: 0, twap_max_observation_change_per_update: 0 };
    let params = Params { twap_start_delay_seconds: 0 };
"""
TRADES = """
    let state = &mut dao.amm.state;
    if let PoolState::Futarchy { spot, pass, fail } = state {
        for p in [spot, pass, fail] { emit(p); }
    } else { unreachable!() }
    for trade in v[7..].chunks_exact(3) {
        let market = [Market::Spot, Market::Pass, Market::Fail][trade[0] as usize];
        let side = [SwapType::Buy, SwapType::Sell][trade[1] as usize];
        state.swap(trade[2], side, market).unwrap();
    }
    let PoolState::Futarchy { mut spot, pass, fail } = state.clone() else { unreachable!() };
    for p in [&spot, &pass, &fail] { emit(p); }
    let new_proposal_state = if v[6] == 1 { ProposalState::Passed } else { ProposalState::Failed };
"""
FOOTER = """
    emit(&spot);
    println!();
    Ok(())
}
fn main() {
    for row in std::io::stdin().lines() {
        let v: Vec<u64> = row.unwrap().split_whitespace().map(|n| n.parse().unwrap()).collect();
        if run(&v).is_err() { println!("reject"); }
    }
}
"""


def build(repo, scratch):
    def read(name):
        rev = f"{REV}:programs/futarchy/src/{name}.rs"
        return subprocess.check_output(["git", "-c", f"safe.directory={repo.as_posix()}",
                                        "-C", repo, "show", rev], encoding="utf-8").splitlines()

    # Extract only in temporary storage. Rust remains under MetaDAO's license.
    amm = read("state/futarchy_amm")
    launch = read("instructions/launch_proposal")
    close = read("instructions/finalize_proposal")
    # Same pinned swaps and arbitrage as scripts/futarchy/compare.ps1.
    swaps = "\n".join(read("lib")[49:52] + amm[15:267] + amm[324:332] + amm[478:590]
                      + ["}"] + amm[620:862])
    for derive in ("AnchorSerialize, AnchorDeserialize, ", ", AnchorSerialize, AnchorDeserialize",
                   ", InitSpace"):
        swaps = swaps.replace(derive, "")
    # Retain both minimum checks, both conditional pool constructors and the
    # original if/else for adding winning inventory. Omit proposal and CPI work.
    code = "\n".join([HEADER, swaps, SETUP, *launch[165:188], *launch[194:221], TRADES,
                      close[235], *close[249:254], *close[267:272], FOOTER])
    binary = scratch / ("reference.exe" if os.name == "nt" else "reference")
    subprocess.run(["rustc", "--edition=2021", "-C", "overflow-checks=yes", "-", "-o", binary],
                   cwd=scratch, input=code, encoding="utf-8", check=True)
    return binary


def cases():
    for spot, minimum in [
        ((1, 9, 100, 5), (0, 0)), ((9, 1, 5, 100), (0, 0)),
        ((2, 2, 0, 0), (1, 1)), ((3, 3, 10, 11), (1, 1)),
        ((9, 8, 17, 0), (5, 4)), ((8, 9, 0, 19), (4, 5)),
        ((9, 9, 7, 11), (4, 4)), ((2**61 + 1, 2**60 + 3, 17, 23), (0, 0)),
    ]:
        for winner in (1, 2):
            yield (*spot, *minimum, winner)
    rng = random.Random(50421)
    for i in range(56):
        x, y = rng.randrange(10**7, 10**9), rng.randrange(10**7, 10**9)
        terms = x, y, rng.randrange(10**4), rng.randrange(10**4), x // 2, y // 2
        trades = []
        for market in (0, 1, 2):
            trades.extend((market, (i + market) % 2, rng.randrange(1000, min(x, y) // 4)))
        for winner in (1, 2):
            yield (*terms, winner, *trades)


def compare(binary, lp):
    inputs = list(cases())
    rows = "".join(" ".join(map(str, case)) + "\n" for case in inputs)
    rust = subprocess.check_output([binary], input=rows, encoding="utf-8").splitlines()
    rejected = snapshots = 0
    for case, row in zip(inputs, rust, strict=True):
        expected = after = None
        if row == "reject":
            rejected += 1
        else:
            values = tuple(map(int, row.split()))
            if len(values) != 28:
                raise ValueError(f"Malformed Rust result for {case}: {row}")
            opened = values[:4], values[4:8], values[8:12]
            expected = opened, values[24:]
            if len(case) > 7:
                after = values[12:16], values[16:20], values[20:24]
                if after[1][:2] == after[2][:2] or after[1][2:] == after[2][2:]:
                    raise AssertionError(f"Fixture must distinguish both winner and fees: {case}")
                snapshots += 1
        actual = lp.compare(case[:4], case[4:6], case[6], after)
        if actual != expected:
            raise AssertionError(f"{case}: Rust={expected} Lean={actual} snapshot={after}")
    if (rejected, snapshots) != (8, 112):
        raise AssertionError(f"Unexpected coverage: {rejected} rejects, {snapshots} snapshots")
    print(f"{len(inputs)} LP cases matched MetaDAO {REV} including {rejected} rejections "
          f"and {snapshots} recoveries from Rust swap fixtures.")


if __name__ == "__main__":
    import test_futarchy_lp as lp

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", type=Path)
    parser.add_argument("--build", type=Path, default=lp.BUILD)
    args = parser.parse_args()
    lp.BUILD = args.build
    lp.BPS = 50  # Match the pinned Rust fee for the injected trading history.
    with tempfile.TemporaryDirectory() as directory:
        compare(build(args.programs.resolve(), Path(directory)), lp)
