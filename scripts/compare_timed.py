#!/usr/bin/env python3
"""Check signed Lean observation and seal instructions against pinned MetaDAO Rust.

python3 -B scripts/compare_timed.py /path/to/MetaDAO/programs --build build

Compare the oracle math on identical inputs. A slot is one Rust timestamp unit
in this test only. All three oracles start together as in the Lean launch.
"""
import argparse
import os
import subprocess
import tempfile
from functools import partial
from pathlib import Path
from struct import unpack_from
from unittest.mock import patch

if __package__:
    from . import compare_lp, test_futarchy_timed as timed
else:
    import compare_lp
    import test_futarchy_timed as timed


HEADER = """
use std::cmp::Ordering;
type Result<T> = std::result::Result<T, ()>;
macro_rules! require_gt  { ($l:expr,$r:expr) => { assert!($l >  $r) }; }
macro_rules! require_gte { ($l:expr,$r:expr) => { assert!($l >= $r) }; }
macro_rules! require_eq  { ($l:expr,$r:expr) => { assert_eq!($l, $r) }; }
macro_rules! require_neq { ($l:expr,$r:expr) => { assert_ne!($l, $r) }; }
"""
DRIVER = """
fn main() {
    for row in std::io::stdin().lines() {
        let v: Vec<u128> = row.unwrap().split_whitespace().map(|n| n.parse().unwrap()).collect();
        let mut pool = Pool {
            oracle: TwapOracle::new(v[0] as i64, v[1], v[2], v[3] as u32),
            base_reserves: 0, quote_reserves: 0,
            base_protocol_fee_balance: 0, quote_protocol_fee_balance: 0,
        };
        for tick in v[5..].chunks_exact(3) {
            pool.base_reserves = tick[1] as u64;
            pool.quote_reserves = tick[2] as u64;
            pool.update_twap(tick[0] as i64).unwrap();
            let o = &pool.oracle;
            print!("{} {} {} ", o.last_updated_timestamp, o.last_observation, o.aggregator);
        }
        println!("{}", pool.get_twap(v[4] as i64).unwrap());
    }
}
"""


def build(repo, scratch):
    def read(name):
        rev = f"{compare_lp.REV}:programs/futarchy/src/{name}.rs"
        return subprocess.check_output(["git", "-c", f"safe.directory={repo.as_posix()}",
                                        "-C", repo, "show", rev], encoding="utf-8").splitlines()

    # Drop only the two Anchor derive attributes. Keep TwapOracle::new,
    # Pool::update_twap and Pool::get_twap unchanged in temporary storage.
    amm = read("state/futarchy_amm")
    code = "\n".join([HEADER, read("lib")[43], *amm[269:324], *amm[325:472], DRIVER])
    binary = scratch / ("oracle.exe" if os.name == "nt" else "oracle")
    subprocess.run(["rustc", "--edition=2021", "-C", "overflow-checks=yes", "-", "-o", binary],
                   cwd=scratch, input=code, encoding="utf-8", check=True)
    return binary


def history(binary, initial, cap, side):
    gov, live = timed.gov, timed.live
    h = timed.Clocked(initial=initial, cap=cap)
    h.launch()
    t = h.t
    inputs = [[timed.OPEN, initial, cap, timed.DELAY, gov.END] for _ in timed.VENUES]
    actual = [[] for _ in timed.VENUES]
    h.trade(side, live.BUY, 250_000)
    # Early, exactly due, same-slot repeat, start-delay boundary and irregular gaps.
    for delta in (59, 60, 60, 119, 120, 195, 255, 340):
        now = timed.OPEN + delta
        t.vm.warp_to_slot(now)
        before = t.pools()
        t.send(h.tick_ix)
        t.assertEqual(t.pools(), before)
        data = t.data(t.pool)
        start, last = unpack_from("<QQ", data, 624)
        t.assertEqual(start, timed.OPEN + timed.DELAY)
        for i, venue in enumerate(timed.VENUES):
            offset = 640 + 32 * i
            inputs[i].extend((now, *before[venue][:2]))
            actual[i].extend((last, timed.wide(data, offset), timed.wide(data, offset + 16)))
        if delta == 120:
            h.trade(live.SPOT, live.SELL, 4_321)
        if delta == 255:
            h.trade(3 - side, live.BUY, 90_000)

    # Compare with Rust at the deadline even when the signed seal lands later.
    t.vm.warp_to_slot(gov.END + 7)
    t.send(h.seal_ix)
    lo_p, lo_f, end, hi_p, hi_f = unpack_from("<5Q", t.data(t.decision), 88)
    t.assertEqual(end, gov.END)
    prices = (hi_p << 64 | lo_p, hi_f << 64 | lo_f)
    rows = "".join(" ".join(map(str, row)) + "\n" for row in inputs)
    output = subprocess.check_output([binary], input=rows, encoding="utf-8")
    expected = [list(map(int, line.split())) for line in output.splitlines()]
    for venue, got, want in zip(timed.VENUES, actual, expected, strict=True):
        t.assertEqual(got, want[:-1], f"oracle trace for venue {venue}, initial={initial}")
    t.assertEqual(prices, (expected[0][-1], expected[1][-1]))  # PASS, FAIL
    return sum(len(row) // 3 for row in actual)


def compare(binary):
    gov = timed.gov
    end = timed.OPEN + 400
    cases = [(timed.SCALE, timed.SCALE // 40), (timed.SCALE, 1 << 80),
             ((1 << 64) + timed.SCALE, 10**10), ((1 << 128) - 17, 31)]
    # proposal() and market() bind their default deadlines at import time.
    with (patch.object(gov, "END", end), patch.object(gov, "proposal", partial(gov.proposal, end=end)),
          patch.object(gov, "market", partial(gov.market, end=end)),
          patch.object(timed, "INTERVAL", 60), patch.object(timed, "DELAY", 120)):
        count = sum(history(binary, initial, cap, side) for initial, cap in cases
                    for side in (timed.live.PASS, timed.live.FAIL))
    print(f"{count} oracle samples and {4 * len(cases)} sealed TWAPs matched MetaDAO "
          f"{compare_lp.REV} at 60 slots per update.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", type=Path)
    parser.add_argument("--build", type=Path, default=timed.BUILD)
    args = parser.parse_args()
    timed.BUILD = args.build
    with tempfile.TemporaryDirectory() as directory:
        compare(build(args.programs.resolve(), Path(directory)))
