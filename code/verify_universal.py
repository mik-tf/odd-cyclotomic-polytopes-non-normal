#!/usr/bin/env python3
"""Zero-float universal generator and verifier for the Full Odd Beck-Hosten Theorem.

Given any three distinct primes 5 <= p < q < r, constructs the exact closed-form Z_2 x Z_2
symmetric Lemma E face (A, X) on the reordered box P x Q x R (sorted by rho(n) = floor(n/5)/n
so 1/7 <= a <= b <= g <= 1/5) with z = 1/3, f1 = 3/4, z0 = (2a + 1)/(6a), and verifies it in exact Q(zeta_{pqr}) rational arithmetic via the exact cyclotomic verifier (zero floating-point trust).
"""
import argparse
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
VER_DIR = REPO_ROOT / "research" / "paper13" / "code" / "g2"
sys.path.insert(0, str(VER_DIR))

import verify


def build_universal_cert(p: int, q: int, r: int) -> dict:
    items = sorted([(F(n // 5, n), n) for n in (p, q, r)])
    (a, P), (b, Q), (g, R) = items
    k, j, m_col = P // 5, Q // 5, R // 5
    assert F(1, 7) <= a <= b <= g <= F(1, 5), f"ratio out of [1/7, 1/5]: {a}, {b}, {g}"
    assert 4 * k < P and 4 * j < Q and 4 * m_col < R

    d1 = (2 * a * b - 2 * a * g + b * g) / (4 * a * b * g)
    d2 = (b * g + 2 * a * g - 2 * a * b) / (4 * a * b * g)
    e1 = (2 * a * b + 2 * a * g - b * g) / (4 * a * b * g)
    e2 = (
        23 * a * b * g
        + 10 * a * b
        + 10 * a * g
        - 4 * a
        + 13 * b * g
        - 4 * b
        - 4 * g
        + 1
    ) / (12 * a * b * g)
    p_v = (2 * b + 1) / (6 * b)
    p0 = (8 * a * b + 4 * a + 4 * b - 1) / (12 * a * b)
    q_v = (2 * g + 1) / (6 * g)
    q0 = (8 * a * g + 4 * a + 4 * g - 1) / (12 * a * g)
    u = (2 - 3 * a) / (2 * (1 - 4 * a))
    v = (
        -23 * a * b * g
        - 16 * a * b
        - 16 * a * g
        + 4 * a
        + 2 * b * g
        + 4 * b
        + 4 * g
        - 1
    ) / (12 * b * g * (1 - 4 * a))
    z = F(1, 3)
    f1 = F(3, 4)
    z0 = (2 * a + 1) / (6 * a)

    for nm, val in (
        ("d1", d1), ("d2", d2), ("e1", e1), ("e2", e2),
        ("p", p_v), ("p0", p0), ("q", q_v), ("q0", q0),
        ("u", u), ("v", v), ("z", z), ("f1", f1), ("z0", z0),
    ):
        assert val > 0, f"entry {nm}={val} not positive"

    S4 = []
    for sa in (0, 1):
        for sb in (0, 1):
            rr = [0, 0, 0, 0, 0]
            cc = [0, 0, 0, 0, 0]
            rr[sa] = 1
            rr[2 + sb] = -1
            cc[1 - sa] = 1
            cc[2 + (1 - sb)] = -1
            S4.append((sa, sb, rr, cc))

    B4 = [
        [-1, 0, 0, 0, 0],
        [0, -1, 0, 0, 0],
        [0, 0, 1, 0, 0],
        [0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0],
    ]
    A5 = [[[0] * 5 for _ in range(5)] for _ in range(5)]
    X5 = [[[F(0)] * 5 for _ in range(5)] for _ in range(5)]

    for r_t in range(5):
        for c_t in range(5):
            A5[4][r_t][c_t] = B4[r_t][c_t]
            if A5[4][r_t][c_t] != 0:
                X5[4][r_t][c_t] = F(0)
            elif r_t == 4 and c_t == 4:
                X5[4][r_t][c_t] = z
            elif r_t == 4:
                X5[4][r_t][c_t] = q_v
            elif c_t == 4:
                X5[4][r_t][c_t] = p_v
            elif (r_t < 2 and c_t < 2) or (r_t >= 2 and c_t >= 2):
                X5[4][r_t][c_t] = u
            else:
                X5[4][r_t][c_t] = v

    for s_idx, (sa, sb, rr, cc) in enumerate(S4):
        for r_t in range(5):
            for c_t in range(5):
                val = B4[r_t][c_t] + rr[r_t] + cc[c_t]
                A5[s_idx][r_t][c_t] = val
                if val != 0:
                    X5[s_idx][r_t][c_t] = F(0)
                elif r_t == 4 and c_t == 4:
                    X5[s_idx][r_t][c_t] = z0
                elif r_t == 4:
                    X5[s_idx][r_t][c_t] = q0
                elif c_t == 4:
                    X5[s_idx][r_t][c_t] = p0
                elif r_t == c_t:
                    X5[s_idx][r_t][c_t] = d1 if (r_t == sa or r_t == 2 + sb) else d2
                elif (r_t < 2 and c_t < 2) or (r_t >= 2 and c_t >= 2):
                    X5[s_idx][r_t][c_t] = f1
                else:
                    X5[s_idx][r_t][c_t] = e1 if (r_t == sa or r_t == 2 + sb) else e2

    s_type = [ii // k if ii < 4 * k else 4 for ii in range(P)]
    r_type = [jj // j if jj < 4 * j else 4 for jj in range(Q)]
    c_type = [ll // m_col if ll < 4 * m_col else 4 for ll in range(R)]

    M = P * Q * R
    ex = lambda ii, jj, ll: ((M // P) * ii + (M // Q) * jj + (M // R) * ll) % M
    x_strs, S_cells, S_exps, a_vals = [], [], [], []
    for ii in range(P):
        st = s_type[ii]
        for jj in range(Q):
            rt = r_type[jj]
            for ll in range(R):
                ct = c_type[ll]
                xv = X5[st][rt][ct]
                av = A5[st][rt][ct]
                x_strs.append(str(xv))
                if av != 0:
                    assert xv == 0
                    S_cells.append([ii, jj, ll])
                    S_exps.append(ex(ii, jj, ll))
                    a_vals.append(av)
                else:
                    assert xv > 0

    return {
        "p": P, "q": Q, "r": R, "m": M, "d": 2,
        "S_cells": S_cells, "S_exps": S_exps, "a": a_vals, "x": x_strs,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--include-2431", action="store_true")
    args = parser.parse_args()
    triples = [
        (5, 7, 11),
        (5, 7, 13),
        (5, 11, 13),
        (7, 11, 13),
        (5, 13, 17),
        (7, 11, 17),
    ]
    if args.include_2431:
        triples.append((11, 13, 17))

    results = []
    for p, q, r in triples:
        t0 = time.time()
        rec = build_universal_cert(p, q, r)
        vinfo = verify.check(rec)
        row = {
            "primes": [p, q, r],
            "reordered_box": [rec["p"], rec["q"], rec["r"]],
            "verified": vinfo,
            "wall_sec": round(time.time() - t0, 3),
        }
        results.append(row)
        print(json.dumps(row), flush=True)

    (HERE / "universal_verification_results.json").write_text(
        json.dumps(results, indent=2) + "\n", encoding="utf-8"
    )


if __name__ == "__main__":
    main()
