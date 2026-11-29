"""Replay the relinearization, the coherent success projection and the decision test."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

import numpy as np

from full_support_on_regular_column_directions import echelon, products, syndrome
from pair_decoder_and_disjoint_column_bases import disjoint_certificate, rank_test
from tensor_syndrome_words_with_full_schur_cube import map_axis, projective, ternary_columns


def actual_label(pairs, cols, square, prime):
    """Solve the literal equation w_i - (a_i+b_i) v_i = -a_i b_i on every site."""
    r = len(cols[0])
    width = r+len(square)
    rows = [[-(a+b)*z for z in col]+[row[i] for row in square]+[-a*b]
            for i,((a,b),col) in enumerate(zip(pairs,cols))]
    reduced, piv = echelon(rows,width,prime)
    if len(piv) < width or any(row[-1] for row in reduced[len(piv):]):
        return None
    return tuple(row[-1] for row in reduced[:r])


def matrix_controls():
    counts = Counter()
    rng = Random(283401)
    for p in (3,5):
        for r in (1,2,3):
            eye = [tuple(int(i == j) for i in range(r)) for j in range(r)]
            choices = [(0,)*r]+eye+[tuple([1]*r)]
            panels = list(product(choices,repeat=2)) if p == 3 else []
            panels += [tuple(rng.choice(choices) for _ in range(rng.randint(1,4))) for _ in range(8)]
            for extra in panels:
                cols = eye + list(extra)
                m = len(cols)
                linear = list(zip(*cols))
                square = products(cols,r,2,p)
                witness = disjoint_certificate(cols,r,p)
                good = 0
                for ts in product(range(1,p),repeat=m):
                    # Independent test: enumerate the span intersections on small ranks by
                    # solving the actual pair equations at a randomly translated hidden word.
                    rank_ok = rank_test(linear,square,ts,range(m),p)
                    hidden = tuple(rng.randrange(p) for _ in range(r))
                    old = [sum(a*b for a,b in zip(hidden,v)) % p for v in cols]
                    pairs = [(v,(v+t) % p) for v,t in zip(old,ts)]
                    label = actual_label(pairs,cols,square,p)
                    assert (label == hidden) == rank_ok and label in (None, hidden)
                    good += rank_ok
                    counts["differences"] += 1
                assert bool(good) == (witness is not None)
                if p**len(square) <= 4000:
                    square_supports = Counter()
                    squared_cols = list(zip(*square))
                    for coeff in product(range(p),repeat=len(square)):
                        mask = tuple(i for i,c in enumerate(squared_cols)
                                     if sum(a*b for a,b in zip(c,coeff)) % p)
                        square_supports[mask] += 1
                    exact_union = F()
                    fourier = F()
                    for form in product(range(p),repeat=r):
                        if not any(form):
                            continue
                        mask = tuple(i for i,c in enumerate(cols) if sum(a*b for a,b in zip(c,form)) % p)
                        fourier += F(1,(p-1)**len(mask))
                        exact_union += F(square_supports[mask],(p-1)**(len(mask)+1))
                    assert exact_union >= max(fourier,1-F(good,(p-1)**m))
                    counts["support_bounds"] += 1
                counts["matrices"] += 1
                if witness is None:
                    continue
                I,J,ts = witness
                assert len(set(I) & set(J)) == 0 and all(ts)
                assert rank_test(linear,square,ts,set(I)|set(J),p)
                assert F(good,(p-1)**m) >= F(p-2,p-1)**r
                rows = list(product(range(p),repeat=r))
                for u in rows[1:]:
                    c = [sum(x*y for x,y in zip(u,v)) % p for v in cols]
                    assert any(a not in (0,t) for a,t in zip(c,ts))
                    counts["forbidden_corners"] += 1
                atoms = Counter(syndrome(cols,y,r,p) for y in product(range(1,p),repeat=m))
                assert set(atoms) == set(rows)
                counts["eligible"] += 1
                counts["syndromes"] += len(atoms)
    # Every syndrome is attainable on this simple six-site ternary block, but the rank test fails.
    cols = [(1,a,b) for a,b in product((1,2),repeat=2)]+[(1,0,0),(1,0,1)]
    assert len({syndrome(cols,y,3,3) for y in product((1,2),repeat=6)}) == 27
    assert disjoint_certificate(cols,3,3) is None
    return counts


def pair_isometry(beta):
    root = np.exp(2j*np.pi/3)
    pairs = tuple(combinations(range(3),2))
    physical = np.array([[root**(c*x)/np.sqrt(2) if x != beta else 0
                          for c in range(3)] for x in range(3)])
    encoded = np.array([[root**(c*beta)*(int(c==a)-int(c==b))/np.sqrt(2)
                         for c in range(3)] for a,b in pairs])
    assert np.allclose(physical.conj().T @ physical,encoded.conj().T @ encoded)
    left = np.linalg.svd(encoded)[0][:,-1]
    right = np.linalg.svd(physical)[0][:,-1]
    unitary = encoded @ np.linalg.pinv(physical) + np.outer(left,right.conj())
    assert np.allclose(unitary @ physical,encoded)
    assert np.allclose(unitary.conj().T @ unitary,np.eye(3))
    return physical,encoded,unitary


def tensor_product(vectors):
    result = np.array([1+0j])
    for v in vectors:
        result = np.kron(result,v)
    return result


def coherent_controls():
    root = np.exp(2j*np.pi/3)
    pairs = tuple(combinations(range(3),2))
    cases = matrix_entries = nonuniform = 0
    small = [[(1,)]*m for m in (1,2,3,4,5,6,7)]
    small += [[(1,0)]*2+[(0,1)]*2,[(1,0)]*2+[(0,1)]*2+[(1,1)]*2]
    for cols in small:
        r,m = len(cols[0]),len(cols)
        dual = list(product(range(3),repeat=r))
        square = products(cols,r,2,3)
        all_labels = [actual_label(z,cols,square,3) for z in product(pairs,repeat=m)]
        good = np.array([label is not None for label in all_labels])
        words = np.array(list(product(range(3),repeat=m)))
        syndromes = words @ np.array(cols) % 3
        for banned in ((0,)*m,tuple((j+1)%3 for j in range(m))):
            maps = [pair_isometry(beta) for beta in banned]
            encoded, branch_probs = [],[]
            for u in dual:
                c = [sum(a*b for a,b in zip(u,v)) % 3 for v in cols]
                branch = tensor_product([data[1][:,v] for data,v in zip(maps,c)])
                retained = np.array([label==u for label in all_labels])
                assert np.allclose(branch*retained,branch*good)
                encoded.append(branch)
                branch_probs.append(float(np.linalg.norm(branch*retained)**2))
                matrix_entries += len(branch)
            p = sum(branch_probs)/len(dual)
            assert np.allclose(p,branch_probs)
            gram = np.array(encoded).conj() @ np.array(encoded).T
            allowed = np.all(words != np.array(banned),axis=1)
            lambdas = []
            for target in dual:
                hit = allowed & np.all(syndromes == target,axis=1)
                lam = int(sum(hit))*3**r/2**m
                lambdas.append(lam)
                assert p <= lam+1e-10
                if p < 1e-12:
                    continue
                # Coherent equality with the retained hidden word, subtraction, inverse
                # of the label computation, and one inverse pair isometry per site.
                phases = np.array([root**(-sum(a*b for a,b in zip(u,target))) for u in dual])
                accepted = phases @ np.array(encoded) * good / np.sqrt(len(dual)*p)
                state = accepted.reshape((3,)*m)
                for i,data in enumerate(maps):
                    state = map_axis(state,i,lambda mat: data[2].conj().T @ mat)
                state = state.flatten()
                ideal = hit.astype(float) / np.sqrt(sum(hit))
                fidelity = abs(np.vdot(ideal,state))**2
                success = float(sum(abs(state[hit])**2))
                assert np.isclose(np.linalg.norm(state),1)
                assert np.isclose(fidelity,p/lam) and fidelity <= success+1e-10
                nonuniform += (1e-8 < fidelity < 1-1e-8)
                cases += 1
            assert np.allclose(np.linalg.eigvalsh(gram),sorted(lambdas))
    return matrix_entries,cases,nonuniform


def repetition_controls():
    counts = 0
    for q in (3,5,7):
        omega = q-1
        for r in (1,2,4,8,16,32,64,128):
            L = 1
            while omega**(L-1) < 16*q*r:
                L += 1
            t = F(1,omega**(L-1))
            p = (1-t)**r
            error = (1+q*t)**r-1
            fourier = (1+t)**r-1
            lam = (1+(t if L%2==0 else t/omega))**r
            assert p/lam >= F(9,10)
            assert error + fourier < F(1,8)
            if r >= 4:
                assert 2*q**r*error > 1
            counts += 1
    return counts


def fine_seed():
    cols = ternary_columns()
    square = products(cols,6,2,3)
    ambiguity = F()
    for u in projective(6):
        zeros = [i for i,v in enumerate(cols) if sum(a*b for a,b in zip(u,v)) % 3 == 0]
        w = len(cols)-len(zeros)
        trace = [[row[i] for i in zeros] for row in square]
        shortened = len(square)-len(echelon(trace,len(zeros),3)[1])
        ambiguity += F(2*3**shortened,2**w)
    assert 2*3**6*ambiguity == F(1211477686569,35184372088832)
    return ambiguity


if __name__ == "__main__":
    print("Matrix, rank, torus and syndrome controls:", dict(matrix_controls()),flush=True)
    print("Physical pair amplitudes, conditioned outputs, imperfect fidelities:",
          coherent_controls(),flush=True)
    print("Logarithmic repetition thresholds:",repetition_controls())
    print("Original fine pair bound on the single ternary seed:",fine_seed())
