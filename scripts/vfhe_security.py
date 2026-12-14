"""Security tables from the lattice estimator.

Settings: 128-bit target, cheapest attack by rop, arora-gb and bkw excluded,
default cost model, unbounded samples.  Modulus q = 2^50 - 2687 (q = 129 mod 256, residue degree 2
in RoKoko's ring).  Every estimator call is cached in vfhe_security_cache.csv, keyed by
(dimension, secret, log2 sigma), so reruns only compute what is missing.

Tables:
  sigma_min(D, secret)   least log2 sigma, on a 0.25 grid, with >= 128 bits in dimension D
  n_min(h, secret, ls)   least n, a multiple of 16, with >= 128 bits at log2 sigma = ls, for a secret
                         of weight h; accepted only if n + 16 is secure as well (the estimator is
                         not exactly monotone in n)
Secrets: 'bin' uniform binary, 'tern' uniform ternary, 'sbin<h>' binary of weight h, 'ster<h>'
ternary of weight h.

Run:  python3 vfhe_security.py build     (fills the cache for the grid in jobs())
Needs Sage importable from python3 and the scripts/estimator submodule (git submodule update --init).
"""

import csv
import math
import os
import sys
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, "vfhe_security_cache.csv")
ESTIMATOR_PATH = os.path.join(HERE, "estimator")
Q = 2**50 - 2687
SECPAR = 128
DENY = ("arora-gb", "bkw")

_cache = None


def _load():
    global _cache
    if _cache is None:
        _cache = {}
        if os.path.exists(CACHE):
            for r in csv.DictReader(open(CACHE)):
                _cache[(int(r["dim"]), r["secret"], float(r["log2_sigma"]))] = float(r["bits"])
    return _cache


def _store(key, bits):
    _load()[key] = bits
    new = not os.path.exists(CACHE)
    with open(CACHE, "a", newline="") as fh:
        w = csv.writer(fh)
        if new:
            w.writerow(["dim", "secret", "log2_sigma", "bits"])
        w.writerow([key[0], key[1], key[2], bits])


def _estimate(dim, secret, ls):
    sys.path.insert(0, ESTIMATOR_PATH)
    from estimator import LWE, ND  # noqa: E402
    from sage.all import log, oo  # noqa: E402
    if secret == "bin":
        Xs = ND.Uniform(0, 1, dim)
    elif secret == "tern":
        Xs = ND.Uniform(-1, 1, dim)
    elif secret.startswith("sbin"):
        Xs = ND.SparseBinary(min(int(secret[4:]), dim // 2), dim)
    elif secret.startswith("ster"):
        h = min(int(secret[4:]), dim // 2)
        Xs = ND.SparseTernary(h - h // 2, h // 2, dim)
    else:
        raise ValueError(secret)
    params = LWE.Parameters(n=dim, q=Q, Xs=Xs, Xe=ND.DiscreteGaussian(2.0**ls), m=oo)
    try:
        costs = LWE.estimate(params, deny_list=DENY, jobs=1, quiet=True)
    except KeyError:
        # The estimator's reporting loop fails when an attack it compares against raised (for very
        # wide noise); retry without the hybrid attacks and log the point, which then rests on the
        # remaining attacks only.
        print(f"hybrid bookkeeping failed at dim={dim} secret={secret} log2_sigma={ls}; retried without hybrids",
              file=sys.stderr, flush=True)
        costs = LWE.estimate(params, deny_list=DENY + ("bdd_hybrid", "bdd_mitm_hybrid", "dual_mitm_hybrid"),
                             jobs=1, quiet=True)
    return min(float(log(c["rop"], 2)) for c in costs.values())


def bits(dim, secret, ls):
    key = (int(dim), secret, round(float(ls), 2))
    c = _load()
    if key not in c:
        _store(key, _estimate(*key))
    return c[key]


def sigma_min(dim, secret, lo=0.0, hi=38.0, step=0.25):
    """Least log2 sigma on the step grid with bits >= SECPAR (bits increase with sigma)."""
    if bits(dim, secret, hi) < SECPAR:
        return None
    while hi - lo > step:
        mid = round((lo + hi) / 2 / step) * step
        if mid in (lo, hi):
            break
        if bits(dim, secret, mid) >= SECPAR:
            hi = mid
        else:
            lo = mid
    return hi


def n_min(h, secret, ls, lo=64, hi=4096, step=16):
    sec = (lambda n: secret.replace("<h>", str(h)))
    if bits(hi, sec(hi), ls) < SECPAR:
        return None
    while hi - lo > step:
        mid = (lo + hi) // 2 // step * step
        if bits(mid, sec(mid), ls) >= SECPAR:
            hi = mid
        else:
            lo = mid
    n = hi
    while bits(n + step, sec(n + step), ls) < SECPAR:
        n += step
    return n


# ------------------------------------------------------------------------------------------------
# the grid of build
# ------------------------------------------------------------------------------------------------
GLWE_DIMS = (512, 768, 1024, 1536, 2048, 3072, 4096)
LWE_WEIGHTS = (30, 61, 124, 249)
LWE_LOG_SIGMAS = tuple(range(13, 35, 3))
GP_DIMS = (2048, 4096)
GP_WEIGHTS = (32, 64)


def jobs():
    out = [("sigma", D, "bin") for D in GLWE_DIMS]
    out += [("sigma", D, "tern") for D in GP_DIMS]
    out += [("sigma", D, f"ster{h}") for D in GP_DIMS for h in GP_WEIGHTS]
    out += [("n", h, s, ls) for h in LWE_WEIGHTS for s in ("sbin<h>", "ster<h>") for ls in LWE_LOG_SIGMAS]
    return out


def run_job(job):
    if job[0] == "sigma":
        return job, sigma_min(job[1], job[2])
    return job, n_min(job[1], job[2], job[3])


TABLE = os.path.join(HERE, "vfhe_security_table.csv")


def build(procs=16):
    js = jobs()
    rows = []
    with get_context("fork").Pool(procs) as pool:
        for job, res in pool.imap_unordered(run_job, js):
            rows.append((job, res))
            print(job, res, flush=True)
    # every worker appended to the cache; rewrite the summary table
    with open(TABLE, "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["kind", "a", "b", "c", "result"])
        for job, res in sorted(rows, key=str):
            w.writerow(list(job) + [""] * (4 - len(job)) + [res if res is not None else "none"])


def load_table():
    """{('sigma', D, secret): log2 sigma_min or None, ('n', h, secret, ls): n_min or None}"""
    out = {}
    for r in csv.DictReader(open(TABLE)):
        res = None if r["result"] == "none" else float(r["result"])
        if r["kind"] == "sigma":
            out[("sigma", int(r["a"]), r["b"])] = res
        else:
            out[("n", int(r["a"]), r["b"], int(r["c"]))] = res
    return out


if __name__ == "__main__":
    if sys.argv[1:] == ["build"]:
        build()
    else:
        print(__doc__)
