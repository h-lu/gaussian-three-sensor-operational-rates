#!/usr/bin/env python3
"""Exact certificate for the finite alphabet harmonic code. No floating point."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

SCALE = 10**12

def upper_power(x, exponent):
    """Round x**exponent upwards on the prescribed decimal grid."""
    base = F(x)
    a, b = exponent.numerator, exponent.denominator
    target = base**a * SCALE**b
    n, d = target.numerator, target.denominator
    lo, hi = 0, 1
    while hi**b * d < n:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo)//2
        if mid**b * d < n:
            lo = mid
        else:
            hi = mid
    assert (hi-1)**b*d < n <= hi**b*d
    return F(hi, SCALE)

def integer_check(x, power, log_bound):
    assert x.numerator**power < x.denominator**power << log_bound

def main():
    p, m = F(1,10), 16
    a, e = p*p + (1-p)**2, p*(1-p)
    b1, b2 = F(1,2), F(1,10)
    z1, z2 = F(1,2), F(19,20)
    g, rate = F(4718,1000), F(108,1000)
    joint, prob = Counter(), Counter()
    for x,y,w in product(range(2),range(2),range(m)):
        mass = p**(x+y)*(1-p)**(2-x-y)/m
        s, d = x-y+2*w, x+y
        joint[s,d] += mass
        prob[s] += mass
    assert sum(prob.values()) == 1
    assert set(prob) == set(range(-1,2*m))
    for s in prob:
        if s % 2:
            assert prob[s] == joint[s,1] == (1 if s in (-1,2*m-1) else 2)*e/m
        else:
            assert prob[s] == a/m
            assert joint[s,2] == p*p/m and joint[s,0] == (1-p)**2/m
    power = upper_power
    es = power(z1,-2*p)*(
        ((1-p)**2+(p*z1)**2)*power(m/a,b1)
        + 2*e*z1*(power(m/e,b1)/m + (1-F(1,m))*power(m/(2*e),b1)))
    ed = power(z2,-2*p)*(
        power(p**2,1-b2)*power(a,b2)*z2*z2
        + power((1-p)**2,1-b2)*power(a,b2)+2*e*z2)
    integer_check(es,1000,2357)
    integer_check(ed,10000,91)
    # Second exact enclosure by summing the joint probability table.
    es_table = sum(v*power(z1,d-2*p)*power(prob[s],-b1)
                   for (s,d),v in joint.items())
    ed_table = sum(v*power(z2,d-2*p)*power(v/prob[s],-b2)
                   for (s,d),v in joint.items())
    integer_check(es_table,1000,2357)
    integer_check(ed_table,10000,91)
    assert (10**10)**200 > 2**937*(9**9)**200
    gap1 = b1*(g-F(4714,1000)) - 2*g/6000
    gap2 = b2*(rate-F(91,1000)) - 2*g/6000
    assert gap1>0 and gap2>0 and g>4
    surplus = F(4937,1000)-g-2*rate
    assert surplus>0
    print("PASS 64 input triples,",len(joint),"joint outcomes,",len(prob),"sums")
    print("E_S upper bound", es)
    print("E_D upper bound", ed)
    print("PASS E_S^1000 < 2^2357 and E_D^10000 < 2^91 by two integer checks")
    print("PASS 4 + 2H2(1/10) > 4937/1000")
    print("Error exponent margins at rank 6000 exceed",gap1,"and",gap2)
    print("Total rate saving per h exceeds",surplus/g)
    print("Analytic exponent checks only. No finite-length decoder simulation.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python -O")
    main()
