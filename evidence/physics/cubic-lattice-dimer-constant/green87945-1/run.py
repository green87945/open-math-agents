#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Cubic dimer lower bound by helical comparison on a weighted bilayer.

Adapted from MarcinSiennicki's #258274 (17890765ef77, Apache-2.0):
open-section Transfer, mask weights, dyadic Rayleigh contractions and
Taylor estimate. This version uses an oblique quotient, a chord on the
second cut and a shared transfer for all seam subsets.
"""

import itertools
import json
import math
import os
from fractions import Fraction

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np



class Transfer:
    def __init__(self,sites,dtype,exterior_bits=20):
        self.n = len(sites)
        self.sites = sites
        self.dtype = dtype
        self.scratch = np.empty(1 << exterior_bits,dtype=dtype)
        self.term = np.empty_like(self.scratch)
        self.plans = []
        for i,(m,b,edges) in reversed(tuple(enumerate(sites))):
            flip = self.n-1-i
            neighbors = [(self.n-1-j,dtype(w/128)) for j,w in edges]
            excluded = {flip,*(j for j,_ in neighbors)}
            external = [j for j in range(self.n) if j not in excluded]
            pinned = external[:max(0,len(external)-exterior_bits)]
            cases = sorted(itertools.product((0,1),repeat=len(neighbors)),key=sum)
            self.plans.append((flip,dtype(m/128),dtype(b/128),neighbors,pinned,cases))

    def apply(self,values):
        axes = values.reshape((2,)*self.n)
        for head,mono,bond,neighbors,pinned,cases in self.plans:
            for case in cases:
                index = [slice(None)]*self.n
                for bit,(neighbor,_) in zip(case,neighbors):
                    index[neighbor] = bit
                for tile in itertools.product((0,1),repeat=len(pinned)):
                    for bit,axis in zip(tile,pinned):
                        index[axis] = bit
                    index[head] = 0
                    vacant = axes[tuple(index)]
                    index[head] = 1
                    occupied = axes[tuple(index)]
                    buf = self.scratch[:vacant.size].reshape(vacant.shape)
                    term = self.term[:vacant.size].reshape(vacant.shape)
                    np.multiply(occupied,bond,out=buf)
                    if mono:
                        np.multiply(vacant,mono,out=term)
                        np.add(buf,term,out=buf)
                    index[head] = 0
                    for bit,(j,weight) in zip(case,neighbors):
                        if bit:
                            continue
                        index[j] = 1
                        neighbor = axes[tuple(index)]
                        if weight==1:
                            np.add(buf,neighbor,out=buf)
                        else:
                            np.multiply(neighbor,weight,out=term)
                            np.add(buf,term,out=buf)
                        index[j] = 0
                    occupied[:] = vacant
                    vacant[:] = buf


def exp_upper(x):
    term = total = Fraction(1)
    for i in range(1,101):
        term *= x/i
        total += term
    return total + term*x/101/(1-x/102)


def products(sites):
    weights = np.array([long/128 for _,long,_ in sites])
    groups = np.ones(1 << len(sites),dtype=np.float64)
    for i,w in enumerate(weights):
        groups.reshape(-1,2,1 << i)[:,1,:] *= w
    return groups


def squared_interval_sum(center,absolute,lower):
    total = Fraction()
    for x,r in zip(center.flat,absolute.flat,strict=True):
        if not (math.isfinite(x) and math.isfinite(r) and r>=0):
            raise ArithmeticError("invalid Rayleigh contraction")
        magnitude = abs(Fraction(float(x)))
        delta = Fraction(float(r)) / (1 << 32)
        if lower:
            base = max(Fraction(),magnitude-delta)
        else:
            base = magnitude+delta
        total += base*base
    return total


def contraction(left,diagonal,right):
    # Use explicit multiply and sum for the proof, and leave the BLAS
    # matrix routines to the numerical trial-vector construction.
    weighted = diagonal*right
    result = np.empty((left.shape[1],right.shape[1]))
    for i,vector in enumerate(left.T):
        result[i] = np.sum(vector[:,None]*weighted,axis=0,dtype=np.float64)
    return result


def section(width, faces, weights):
    """Site order is 4*y+z. Numbers passed to Transfer are in units of 1/128."""
    a, bx, by, c, d, ex, ix, chord = weights
    result = []
    for y in range(width):
        side = y in faces
        for z in range(4):
            i = 4*y + z
            outer = z in (0, 3)
            edges = []
            if z < 3:
                edges.append((i+1, 128))
            if y+1 < width:
                edges.append((i+4, 128+by*outer))
            if z == 0 and side:
                edges.append((i+3, chord))
            result.append((a*outer+(c if outer else d)*side,
                           128+bx*outer+(ex if outer else ix)*side, edges))
    return result


def check_witness(q):
    if not (2.0**-80 <= q.min() and q.max() <= 2):
        raise ArithmeticError("bad trial range")


def upper_ratio(q, y, depth):
    """Compare componentwise with an inward-rounded multiple of q."""
    if not (y.min() > 2.0**-600 and y.max() < 2.0**600):
        raise ArithmeticError("bad image range")
    chunk = 1 << 17
    tiles = range(0, q.size, chunk)
    maximum = max((y[i:i+chunk] / q[i:i+chunk]).max() for i in tiles)
    bound = Fraction(math.ceil(maximum*10**6)+10, 10**6)
    threshold = bound * (1-Fraction(1, 2**53))**depth
    gain = np.nextafter(float(threshold), 0.)
    if not 0 < Fraction(float(gain)) <= threshold:
        raise ArithmeticError("incorrect comparison threshold")
    for i in tiles:
        rhs = np.nextafter(gain*q[i:i+chunk], 0.)
        if np.any(y[i:i+chunk] > rhs):
            raise ArithmeticError("comparison failed")
    return bound


def open_upper(weights):
    op = Transfer(section(6, {0, 5}, weights), np.float64)
    q = np.ones(1 << 24)
    for _ in range(26):
        op.apply(q)
        q /= q.max()
    check_witness(q)
    image = q.copy()
    op.apply(image)
    return upper_ratio(q, image, 5*24)


def seams(weights):
    # All four seam sites are the top four bits of the half mask.
    rows = np.arange(1 << 16)
    for s in range(16):
        bits = s << 12
        w = (1 + Fraction(weights[2])/128)**((s & 9).bit_count())
        yield rows[(rows & bits) == 0], bits, w


def apply_columns(op, f):
    h = f.copy(order="F")
    for col in h.T:
        op.apply(col)
    return h


def trial_basis(half, weights, rank=40, steps=10):
    # Numerical search only. For a prescribed seam, H_S f is a row
    # restriction of H f, so all 16 images need just one transfer each step.
    op = Transfer(half, np.float64)
    root = np.sqrt(products(half))
    start = np.ones(root.shape)
    for _ in range(20):
        op.apply(start)
        start /= start.max()
    basis = (root*start).reshape(-1, 1)
    basis /= np.linalg.norm(basis)
    for _ in range(steps):
        y = apply_columns(op, basis/root[:, None])
        r = basis.shape[1]
        image = np.zeros((len(root), 16*r), order="F")
        for rows, offset, w in seams(weights):
            s = offset >> 12
            image[rows, s*r:(s+1)*r] = (
                math.sqrt(float(w))*root[rows, None]*y[rows | offset])
        eig, u = np.linalg.eigh(image.T @ image)
        keep = min(rank, np.count_nonzero(eig > eig[-1]*1.e-14))
        basis = (image @ u[:, -keep:])/math.sqrt(eig[-1])
        del image
    f = np.rint((basis/root[:, None]) * 2**27) / 2**27
    if not (np.abs(f).max() <= 2**10):
        raise ArithmeticError("bad dyadic trial")
    return np.asfortranarray(f)


def wide_lower(weights):
    half = section(4, {0}, weights)
    op = Transfer(half, np.float64)
    f = trial_basis(half, weights)
    positive = np.abs(f)
    d = products(half)[:, None]
    gram = contraction(f, d, f)
    control = contraction(positive, d, positive)
    denominator = squared_interval_sum(gram, control, False)
    if not denominator:
        raise ArithmeticError("zero trial")
    y = apply_columns(op, f)
    yabs = apply_columns(op, positive)
    numerator = Fraction()
    for rows, offset, w in seams(weights):
        block = contraction(f[rows], d[rows], y[rows | offset])
        ctrl = contraction(positive[rows], d[rows], yabs[rows | offset])
        numerator += w*squared_interval_sum(block, ctrl, True)
    return numerator/denominator


def gate(a, bx, by):
    """Two layers at once. i, j are the two input slots, p, j|q their replacements."""
    g = np.zeros((4, 4, 4, 4))
    for i, j, p, q in itertools.product(range(4), repeat=4):
        if (i & p) or ((i | p | j) & q):
            continue
        rest = 3 ^ i ^ p ^ q
        monomers = (1., a, a*a)[rest.bit_count()]
        g[i, j, p, j | q] = (1., bx, bx*bx)[p.bit_count()] * (1., by, by*by)[q.bit_count()] * (
            monomers + (rest == 3))
    return g.reshape(16, 16)


def apply_rows(mat, source, certified):
    # Each independent 16-vector is one column of source.
    if not certified:
        return mat @ source
    out = np.zeros_like(source)
    for i, row in enumerate(mat):
        for j, value in enumerate(row):
            if value:
                out[i] += value * source[j]
    return out


def two_slots(v, mat, w, k, certified):
    # Store slot 0 first, then -2, -4, ... so k and k-2 are adjacent.
    j = (k*pow(-2, -1, w)) % w
    batch = 1 << 17
    if j == w-1:
        # The pair straddles the ends. Put the last axis first.
        z = v.reshape(4, -1, 4)
        for start in range(0, z.shape[1], batch):
            tile = z[:, start:start+batch, :]
            src = tile.transpose(2, 0, 1).reshape(16, -1)
            y = apply_rows(mat, src, certified)
            tile[:] = y.reshape(4, 4, -1).transpose(1, 2, 0)
    else:
        z = v.reshape(4**j, 16, -1)
        width = z.shape[-1]
        if width > batch:
            for start in range(0, width, batch):
                tile = z[:, :, start:start+batch]
                for block in tile:
                    block[:] = apply_rows(mat, block, certified)
        else:
            count = batch // width
            for start in range(0, len(z), count):
                tile = z[start:start+count]
                if certified:
                    src = tile.transpose(1, 0, 2).reshape(16, -1)
                    y = apply_rows(mat, src, True)
                    tile[:] = y.reshape(16, -1, width).transpose(1, 0, 2)
                else:
                    tile[:] = mat @ tile


def helical_upper(weights, w=13):
    a, bx, by = weights[:3]
    mat = gate(a/128, 1+bx/128, 1+by/128)
    q = np.ones(4**w)
    for turn in range(24):
        for k in reversed(range(w)):
            two_slots(q, mat, w, k, False)
        q /= q.max()
    # Only the last sweep enters the certificate.
    check_witness(q)
    y = q.copy()
    for k in reversed(range(w)):
        two_slots(y, mat, w, k, True)
    return upper_ratio(q, y, 10*w)


def endpoint(p, q, c, w):
    # exp(4*w*b) <= (p/q)^w / c^2
    limit = (p/q)**w / c**2
    scale = 10**9
    lo, hi = 440000000, 457600000
    if exp_upper(Fraction(4*w*lo, scale)) > limit:
        raise ArithmeticError("initial endpoint")
    while hi-lo > 1:
        mid = (hi+lo)//2
        if exp_upper(Fraction(4*w*mid, scale)) <= limit:
            lo = mid
        else:
            hi = mid
    return f"0.{lo:09d}"


def main():
    np.seterr(divide="raise", over="raise", invalid="raise")
    if np.finfo(float).nmant != 52:
        raise ArithmeticError("expected binary64")
    one = np.float64(1)
    half = np.float64(2.0**-53)
    if one+half != one or one+3*half != np.nextafter(np.nextafter(one, 2.), 2.):
        raise ArithmeticError("round to nearest required")

    # Units of 1/128. The last weight is the auxiliary 0-to-3 edge.
    weights = (23.75, 20.75, 20.5, 29.25, 24, 33.5, 45, 41.75)
    w = 13
    p = wide_lower(weights)
    p = Fraction((10**5*p)//1, 10**5)
    print("P >=", p, flush=True)
    q = open_upper(weights)
    print("Q <=", q, flush=True)
    c = helical_upper(weights, w)
    print("C <=", c, flush=True)
    print(json.dumps({"interval": [endpoint(p, q, c, w), "0.4576"]}))


if __name__ == "__main__":
    main()
