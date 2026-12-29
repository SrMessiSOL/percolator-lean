#!/usr/bin/env python3
"""Compare the spot ELF in signed LiteSVM transactions with MetaDAO's Rust Pool.swap.

python3 -B scripts/compare_spot.py /path/to/MetaDAO/programs [build/futarchy_spot.so]

Requires solders==0.29.0, rustc and the pinned Git commit. PoolState::Spot delegates
to Pool.swap after updating the oracle. This check covers positive-output trades
between proposals and excludes the oracle, conditional markets and error parity.
"""

import argparse
import os
import random
import subprocess
import tempfile
from pathlib import Path

import test_futarchy_spot as spot


REV = "9736d016c3d1ee39560d8aee6a1148769f3e2e3a"
HEADER = """
type Result<T> = std::result::Result<T,()>;
pub struct TwapOracle;
macro_rules! require_neq { ($a:expr,$b:expr) => { assert_ne!($a,$b) }; }
macro_rules! require_gte { ($a:expr,$b:expr) => { assert!($a >= $b) }; }
"""
DRIVER = """
}
fn main() {
    let mut args = std::env::args().skip(1).map(|s| s.parse::<u64>().unwrap());
    let mut p = Pool { oracle: TwapOracle, base_reserves: args.next().unwrap(),
        quote_reserves: args.next().unwrap(), base_protocol_fee_balance: 0,
        quote_protocol_fee_balance: 0 };
    for row in std::io::stdin().lines() {
        let row = row.unwrap();
        let (side, amount) = row.split_once(' ').unwrap();
        let dir = match side { "sell" => SwapType::Sell, "buy" => SwapType::Buy, _ => panic!() };
        let out = p.swap(amount.parse().unwrap(), dir).unwrap();
        println!("{} {} {} {} {}", out, p.base_reserves, p.quote_reserves,
            p.base_protocol_fee_balance, p.quote_protocol_fee_balance);
    }
}
"""


def build(repo, scratch):
    def read(name):
        rev = f"{REV}:programs/futarchy/src/{name}.rs"
        return subprocess.check_output(["git", "-c", f"safe.directory={repo.as_posix()}",
                                        "-C", repo, "show", rev], encoding="utf-8").splitlines()

    source = read("state/futarchy_amm")
    # Exact fee constants, Pool fields, SwapType, k and swap. Drop Anchor derives.
    body = read("lib")[49:52] + source[325:332] + ["#[derive(PartialEq)]"] + source[479:546]
    code = HEADER + "\n".join(body) + DRIVER
    binary = scratch / ("reference.exe" if os.name == "nt" else "reference")
    subprocess.run(["rustc", "--edition=2021", "-C", "overflow-checks=yes", "-", "-o", binary],
                   cwd=scratch, input=code, encoding="utf-8", check=True)
    return binary


def compare(binary, scale):
    pool = spot.Spot()
    pool.setUp()
    pool.fund(base=2 * scale + 3, quote=scale + 7, wallet=16 * scale)
    pool.start(50)
    rng = random.Random(scale)
    sizes = [199, 200, 201, 399, 400, 401] + [rng.randint(500, scale // 16) for _ in range(122)]
    trades = [(side, gross) for gross in sizes for side in ("sell", "buy")]
    rng.shuffle(trades)
    rows = "".join(f"{side} {gross}\n" for side, gross in trades)
    reference = subprocess.check_output([binary, *map(str, pool.reserves)], input=rows,
                                        encoding="utf-8").splitlines()
    for step, ((side, gross), row) in enumerate(zip(trades, reference, strict=True)):
        out, x, y, base_fee, quote_fee = map(int, row.split())
        i, j, op = (0, 1, spot.SELL) if side == "sell" else (1, 0, spot.BUY)
        try:
            pool.assertGreater(out, 0)
            pool.send(pool.swap(op, gross), transfers=2)
            pool.reserves, pool.fees = [x, y], [base_fee, quote_fee]
            pool.balances[i] -= gross
            pool.balances[j] += out
            pool.check()  # Entire pool record, both wallets, both SPL vaults and both treasuries.
        except AssertionError as exc:
            raise AssertionError(f"scale={scale} step={step} {side} {gross} Rust={row}") from exc
    pool.collect(0)
    pool.collect(1)
    return len(trades)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", type=Path)
    parser.add_argument("elf", type=Path, nargs="?", default=spot.ELF)
    args = parser.parse_args()
    spot.ELF = args.elf
    with tempfile.TemporaryDirectory() as directory:
        rust = build(args.programs.resolve(), Path(directory))
        count = sum(compare(rust, scale) for scale in (10**8, 10**11, 10**14, 2**55))
    print(f"{count} swaps matched MetaDAO {REV} at 50 bps across four spot histories.")
