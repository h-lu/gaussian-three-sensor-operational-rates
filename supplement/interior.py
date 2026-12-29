#!/usr/bin/env python3
"""Check the worked example using exact rationals. No classification or search."""
from fractions import Fraction as F
from math import comb, gcd
from pathlib import Path
import json


def calculation():
    case = json.loads(Path(__file__).with_suffix(".json").read_text())
    assert case["readings"] == [[[1, 0]], [[0, 1]], [[1, 1]]]
    assert case["target"] == [[1, 3]] and case["prices"] == [1, 1, 1]
    a = tuple(map(F, case["rates"]))
    assert a == (F(3, 4), F(51, 100), F(51, 100))

    # Each two readings determine the input. The target form and each
    # single reading are linearly independent, so each pair cut has rank one.
    (x, y, z), demand = [m[0] for m in case["readings"]], case["target"][0]
    def det(p, q):
        return p[0]*q[1] - p[1]*q[0]
    assert all(det(u, v) != 0 for u, v in ((x,y), (x,z), (y,z)))
    assert all(det(u, demand) != 0 for u in (x,y,z))
    assert [x[i]+y[i] for i in range(2)] == z
    # K is spanned by the demand row. No coordinate line lies in K.
    assert all(det(demand, u) != 0 for u in ([1,0], [0,1], [1,1]))
    k, c, mu, tau, f = 1, 1, 1, 0, 0
    h = 2*mu-c-f
    outer = k+tau+F(c+f,2)
    inner = k+tau+mu
    assert h == 1 and (outer,inner) == (F(3,2),2)

    total = sum(a)
    delta = tuple(total-v-1 for v in a)          # pair opposite sensor i
    doubled = tuple(total+v-(k+tau+1) for v in a)
    slacks = a + delta + doubled + (total-outer,)
    assert len(slacks) == 10 and min(slacks)>0
    assert delta == (F(1,50), F(13,50), F(13,50))
    assert doubled == (F(13,25), F(7,25), F(7,25))
    price_floor = inner-F(h,3)                  # Proposition 7.6
    assert F(5,3) == price_floor < total == F(177,100) < inner

    # Section 7, with i = 1. Compute the ceiling of log_2 exactly.
    slope = demand[1]
    coefficients = (-slope, 1, slope-1)
    assert gcd(*coefficients) == 1 and sum(coefficients) == 0
    rest = tuple(abs(v) for v in coefficients[1:])
    t = (max(rest)-1).bit_length()
    n, rp = 4, sum(rest)
    assert n >= t
    P = sum(F(comb(n,v),2**v) for v in range(t)) + F(rp*comb(n,t),2**t)
    Q = F(sum(comb(n,v) for v in range(t)),2**n)
    assert (t,rp,P,Q) == (1,3,7,F(1,16))
    # The lower bound on s/b and upper bounds on d_i/b are compatible
    # with (7.28) only if lhs <= rhs after the vanishing terms drop out.
    assert P>=1 and 0<=Q<=1
    saving = inner-total
    lhs = (1-Q)*saving
    rhs = (P-1)*delta[0]+Q*min(delta[1:])
    assert lhs == F(69,320) and rhs == F(109,800)
    assert lhs-rhs == F(127,1600)>0
    return {
        "rates": list(map(str,a)), "total": str(total),
        "outer_slacks": {"100": list(map(str,a)), "110_by_omitted_index": list(map(str,delta)),
                         "211": list(map(str,doubled)), "111": str(total-outer)},
        "proposition_7_6": str(price_floor), "above_price_floor_by": str(total-price_floor),
        "inner_total": str(inner), "saving_lower_coefficient": str(saving),
        "theorem_7_5": {"i":1, "coefficients":coefficients, "t":t, "R_prime":rp, "n":n,
                        "P_n":str(P), "Q_n":str(Q), "lhs_lower":str(lhs),
                        "rhs_upper":str(rhs), "contradiction_gap":str(lhs-rhs)},
        "consequence": "Excluded even for subsequential MSE by (7.8) and (7.28)."
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    print(json.dumps(calculation(), indent=2, sort_keys=True))
