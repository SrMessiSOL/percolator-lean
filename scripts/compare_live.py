#!/usr/bin/env python3
"""Compare every signed swap in a live proposal with pinned MetaDAO Rust.

python3 -B scripts/compare_live.py /path/to/MetaDAO/programs --build build

Rust is a separate pricing oracle for the test. It never initializes or mutates the
bank. The Lean program receives only the market, direction, amount and slippage limit.
"""
import argparse
import random
import subprocess
import tempfile
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import compare_lp as reference, test_futarchy_live as live
else:
    import compare_lp as reference
    import test_futarchy_live as live


def build(repo, scratch):
    # Keep the exact launch/swap/arbitrage/finalization code extracted by compare_lp.
    # Print each returned amount and the 12 ledger words immediately after its swap.
    call = "state.swap(trade[2], side, market).unwrap()"
    if reference.TRADES.count(call) != 1:
        raise RuntimeError("The Rust comparison driver changed")
    trace = reference.TRADES.replace(call + ";", """
        print!("{} ", """ + call + """);
        if let PoolState::Futarchy { spot, pass, fail } = state {
            for p in [spot, pass, fail] { emit(p); }
        } else { unreachable!() }
    """)
    with patch.object(reference, "TRADES", trace):
        return reference.build(repo, scratch)


def cases():
    # Both outcomes see the exact same history. Exercise odd reserves, fee
    # boundaries, tiny swaps with zero search step and products wider than u64.
    for scale in (10**6, 10**9, 10**12, 2**48):
        balances = 2 * scale + 3, scale + 7
        rng = random.Random(scale)
        orders = []
        for group in range(8):
            batch = [(m, b, rng.randrange(scale // 200, scale // 6) if group else 199 + (m + b) % 3)
                     for m in (0, 1, 2) for b in (0, 1)]
            rng.shuffle(batch)
            orders.extend(batch)
        for winner in (live.PASS, live.FAIL):
            yield balances, winner, orders


def pools(row):
    return row[:4], row[4:8], row[8:12]


def rust_trace(binary, balances, winner, orders):
    # The Lean wire uses buy=1, whereas Rust's driver indexes [Buy, Sell].
    trades = [value for m, buy, gross in orders for value in (m, 1 - buy, gross)]
    case = [*balances, 0, 0, 0, 0, winner, *trades]
    row = subprocess.check_output([binary], input=" ".join(map(str, case)) + "\n", encoding="utf-8")
    values = tuple(map(int, row.split()))
    if len(values) != 28 + 13 * len(orders):
        raise ValueError(f"Invalid Rust trace length {len(values)}")
    changes = [(values[i], pools(values[i + 1:i + 13])) for i in range(12, len(values) - 16, 13)]
    if changes[-1][1] != pools(values[-16:]):
        raise ValueError("Rust trace ended before settlement")
    return pools(values), changes, values[-4:]


def compare(binary):
    count = histories = 0
    improved = {0: 0, 1: 0, 2: 0}
    for balances, winner, orders in cases():
        initial, changes, final = rust_trace(binary, balances, winner, orders)
        h = live.History(winner, balances, bps=50)
        t = h.t
        t.assertEqual(t.pools(), initial)
        for i, (order, (expected, ledger)) in enumerate(zip(orders, changes, strict=True)):
            try:
                # Use identical orders for both binaries, never pass the
                # oracle's desired output or any intermediate pool state to Lean.
                got, bonus = h.trade(*order)
                t.assertEqual(got, expected)
                t.assertEqual(t.pools(), ledger)
            except AssertionError as exc:
                raise AssertionError(f"balances={balances} winner={winner} step={i} order={order} "
                                     f"Rust={(expected, ledger)}") from exc
            count += 1
            improved[order[0]] += int(bonus > 0)
        t.assertEqual(h.finish(), final)
        histories += 1
    if not all(improved.values()):
        raise AssertionError(f"Missing profitable arbitrage coverage: {improved}")
    print(f"{count} live swaps and {histories} settlements matched MetaDAO {reference.REV} "
          f"at 50 bps. Swaps improved by arbitrage on spot, PASS and FAIL: {tuple(improved.values())}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", type=Path)
    parser.add_argument("--build", type=Path, default=live.BUILD)
    args = parser.parse_args()
    live.BUILD = args.build
    with tempfile.TemporaryDirectory() as directory:
        compare(build(args.programs.resolve(), Path(directory)))
