#!/usr/bin/env python3
"""Exact small rational examples for Sections 2 and 3.

With a JSON input, evaluate the two polyhedra and the endpoint tests.
With no input, rerun the included examples. All matrix data are explicit.
"""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
from structure import (EDGES, I, R, basis, direct, invariants, sy,
                       test_observation_space, vcat)

BOTH = "inner = region = outer"
INNER = "inner = region, a proper subset of outer"
BETWEEN = "inner is a proper subset of region, region is a proper subset of outer"
OPEN = "region is a proper subset of outer, inner equality undecided by this test"
YES = "attainable at all sufficiently large precisions"
NO = "excluded even on subsequences"
UNRESOLVED = "undecided by this test"


def rational(x):
    if type(x) is int or (type(x) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", x)):
        return R(x)
    raise ValueError("Use integers or rational strings such as -2/3.")


def vector(seq):
    if not isinstance(seq, list) or len(seq)!=3:
        raise ValueError("A vector must have three entries.")
    result = list(map(rational, seq))
    if min(result)<0:
        raise ValueError("Negative prices and budgets are outside the model.")
    return result


def matrices(obj):
    """Pass to independent support columns and to a basis of target rows."""
    readings = obj["readings"]
    if not isinstance(readings, list) or len(readings)!=3:
        raise ValueError("Three reading matrices are required.")
    arrays = readings+[obj["target"]]
    if any(not isinstance(a,list) for a in arrays):
        raise ValueError("Every matrix must be a list of rows.")
    if any(not isinstance(row,list) for a in arrays for row in a):
        raise ValueError("Every row must be a list.")
    widths = {len(row) for a in arrays for row in a}
    if len(widths)>1:
        raise ValueError("Inconsistent matrix widths.")
    n = next(iter(widths),0)
    def mat(a):
        return sy.Matrix(len(a),n,[rational(x) for row in a for x in row])
    *rs,F = [mat(a) for a in arrays]
    stack = vcat(*rs)
    independent = list(stack.rref()[1])
    if vcat(stack,F).rank()!=len(independent):
        raise ValueError("The target must be a function of the readings.")
    return [basis(m[:,independent].T).T for m in rs], basis(F[:,independent].T).T


def minima(rows,prices):
    """Table 1 and (2.7), including zeros and price ties."""
    single,pair,doubled,outer,inner = rows
    i,j,l = sorted(I,key=lambda x:-prices[x])
    x,y,z = [prices[t] for t in (i,j,l)]
    base = (max(0,x-y-z)*single[i]+(y-z)*pair[tuple(sorted((i,j)))]
            +min(z,x-y)*doubled[i])
    return {"outer":str(base+max(0,y+z-x)*outer),
            "inner":str(base+max(0,y+z-x)*inner)}


def membership(rows,rates,status):
    single,pair,doubled,outer,inner = rows
    total = sum(rates)
    slacks = ([rates[i]-single[i] for i in I]
              +[rates[i]+rates[j]-pair[i,j] for i,j in EDGES]
              +[total+rates[i]-doubled[i] for i in I]+[total-outer])
    included = min(slacks)>=0 and total>=inner
    def answer(result):
        if included:
            return YES
        if min(slacks)<=0 or result in (INNER,BOTH):
            return NO
        return UNRESOLVED
    return {"in_outer":bool(min(slacks)>=0),"in_inner":bool(included),
            **{k:answer(v) for k,v in status.items()}}


def classify(obj):
    rs,F = matrices(obj)
    data = direct(rs,F)
    first = invariants(data,R(-1))
    slopes = [q for (p,q),d in first["mus"].items()
              if p==1 and q not in (0,1) and 2*d>first["c"]+first["f"]]
    assert len(slopes)<=1
    slope = slopes[0] if slopes else None
    inv = first if slope is None or slope==-1 else invariants(data,slope)
    cycles,private = test_observation_space(rs,F,inv)
    n,k = F.cols,F.rows
    h = 0 if slope is None else inv["h"]
    single,pair,doubled,outer,inner = inv["rows"]
    assert 2*(inner-outer)==h
    result = dict(support_dimension=n, target_rank=k, cycles=cycles,
                  private_dimensions=private, max_twice_gap_at_fixed_rank=min(cycles,k,n-k),
                  c=inv["c"], f=inv["f"], tau=inv["tau"],
                  exception=None if slope is None else str(slope), twice_gap=h,
                  rows={"100":single, "110":[pair[e] for e in EDGES], "211":doubled,
                        "111_outer":str(outer), "111_inner":str(inner)})
    if slope is None:
        mse=uniform=BOTH
    else:
        result.update(mu=inv["mu"],r=inv["r"])
        if slope in (R(-1),R(1,2),R(2)):
            order = {R(-1):I, R(1,2):(2,0,1), R(2):(2,1,0)}[slope]
            # A sign change at one whole sensor is an invertible local map.
            rotated = invariants(direct([rs[i] for i in order],F), R(-1))
            assert (rotated["h"],rotated["r"])==(h,inv["r"])
            chi = rotated["chi"]
            assert inv["r"]<=chi<=min(k,n-k)
            result.update(chi=chi, difference_order=[i+1 for i in order])
            uniform = INNER
            mse = INNER if chi<=8 else (BETWEEN if inv["r"]>=6000 else OPEN)
        else:
            mse=uniform=BETWEEN
    status = {"MSE":mse,"uniform":uniform}
    result["endpoints"]=status
    if "prices" in obj:
        result["polyhedral_minima"]=minima(inv["rows"],vector(obj["prices"]))
    if "rates" in obj:
        result["budget"]=membership(inv["rows"],vector(obj["rates"]),status)
    return result


def examples():
    def cycle(slope,m=1):
        eye = sy.eye(2*m)
        x,y = eye[:m,:],eye[m:,:]
        rows = lambda M: [[str(v) for v in row] for row in M.tolist()]
        return {"readings":[rows(w) for w in [x,y,x+y]],"target":rows(x+slope*y)}
    point = json.loads(Path(__file__).with_name("figure-1.json").read_text())
    assert classify(point)["rows"]==classify(cycle(3))["rows"]
    example = classify(point)
    assert example["exception"]=="3" and example["twice_gap"]==1
    assert example["endpoints"]=={"MSE":BETWEEN,"uniform":BETWEEN}
    assert example["polyhedral_minima"]=={"outer":"3/2","inner":"2"}
    assert example["budget"]["MSE"]==example["budget"]["uniform"]==NO
    assert example["budget"]["in_outer"] and not example["budget"]["in_inner"]
    print("PASS Figure 1 at Q. Pair equality excludes the point for both criteria.")
    for rates,want in [([0,1,1],YES), ([0,0,0],NO), (["5/8"]*3,UNRESOLVED)]:
        case = classify(dict(point,rates=rates))
        assert case["budget"]["MSE"]==case["budget"]["uniform"]==want
    print("PASS inner, outside and undecided budget branches")
    for slope in (R(-1),R(1,2),R(2)):
        for m in (1,8,9):
            out = classify(dict(cycle(slope,m),prices=[0,3,2]))
            assert out["chi"]==out["r"]==m
            assert out["endpoints"]=={"MSE":INNER if m<=8 else OPEN,"uniform":INNER}
            assert set(out["polyhedral_minima"].values())=={str(2*m)}
    print("PASS harmonic permutations at dimensions 1, 8 and 9, including zero prices")
    nonscalar = {"readings":[[[1,0,0,0],[0,1,0,0]], [[0,0,1,0],[0,0,0,1]],
                             [[1,0,1,0],[0,1,0,1]]],
                 "target":[[1,0,0,1]],"prices":[1,1,1],"rates":["1/2"]*3}
    out = classify(nonscalar)
    assert out["endpoints"]["MSE"]==BOTH and out["budget"]["uniform"]==NO
    assert out["c"]==out["f"]==1 and out["exception"] is None
    assert set(out["polyhedral_minima"].values())=={"2"}
    print("PASS four-variable example with exact outer total 2")
    trivial = classify({"readings":[[],[],[]],"target":[],"rates":[0,0,0]})
    assert trivial["budget"]["MSE"]==YES and trivial["support_dimension"]==0
    redundant = classify({"readings":[[[1,1],[2,2]],[],[]],"target":[[3,3],[1,1]]})
    assert redundant["target_rank"]==redundant["support_dimension"]==1
    for entry in (dict(point,prices=[1,0.5,1]),dict(point,rates=[-1,1,1]),
                  dict(point,readings=[[],[],[]]),dict(point,target=[[1,2,3]])):
        try:
            classify(entry)
        except ValueError:
            continue
        raise AssertionError("Invalid input accepted")
    print("PASS zero, redundant and invalid input checks")
    print("Exact rational table and endpoint checks only. No search over codes.")


def catalogue(path):
    """Treat the exported matrices as ordinary inputs and check the row data."""
    entries = set()
    totals = {}
    for row in path.read_text().splitlines():
        obj = json.loads(row)
        key = (obj["coefficient"], obj["index"])
        assert key not in entries
        entries.add(key)
        dims = obj["dimensions"]
        fresh = classify(dict(obj,prices=[1,1,1]))
        assert obj["rows"]==fresh["rows"]
        assert obj["parameters"]==fresh["support_dimension"] and dims["k"]==fresh["target_rank"]
        assert all(dims[s]==fresh[s] for s in ("c","f","tau"))
        expected = obj["coefficient"] if dims["h"]>0 else None
        assert fresh["exception"]==expected and fresh["twice_gap"]==max(0,dims["h"])
        assert fresh["polyhedral_minima"]=={"outer":obj["rows"]["111_outer"],
                                             "inner":obj["rows"]["111_inner"]}
        totals[expected] = totals.get(expected,0)+1
        if expected is not None:
            assert fresh["mu"]==dims["mu"] and fresh["r"]==dims["r"]
            if expected=="-1":
                assert fresh["chi"]==dims["chi"]
    assert entries=={(s,i) for s in ("-1","3","2/3") for i in range(1,42)}
    assert totals=={None:120,"-1":1,"3":1,"2/3":1}
    print("PASS 123 catalogue inputs recovered, including unit prices, 3 exceptional systems")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without Python -O")
    cli = ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("input",type=Path,nargs="?",help="A JSON file with readings and target.")
    mode.add_argument("--catalogue",type=Path,help="Also check the 123 systems from structure.py.")
    arg = cli.parse_args()
    if arg.input:
        print(json.dumps(classify(json.loads(arg.input.read_text())),indent=2,sort_keys=True))
    else:
        examples()
        if arg.catalogue:
            catalogue(arg.catalogue)
