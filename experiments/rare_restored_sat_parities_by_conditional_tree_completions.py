"""Uniform sampling after a low-degree test of an additive label on a counted tree."""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import comb, prod
from random import SystemRandom

from compressing_restored_observations_on_a_signed_product_fiber import RestoredObservations
from semilinear_shift_grouping import linear


@dataclass(frozen=True)
class Choice:
    state: object
    child_states: tuple
    label: int


@dataclass(frozen=True)
class Tree:
    # Root at index 0. Each child index is larger than its parent's.
    children: tuple
    offers: tuple
    root: object

    def __post_init__(self):
        n = len(self.children)
        if (not n or n != len(self.offers) or
                sorted(v for row in self.children for v in row)!=list(range(1,n))):
            raise ValueError("expected one rooted tree")
        for i,children in enumerate(self.children):
            if any(v<=i for v in children) or any(
                    len(t.child_states)!=len(children) for t in self.offers[i]):
                raise ValueError("expected a parent-first order and one state per child")

    def labels(self):
        return tuple(tuple(t.label for t in menu) for menu in self.offers)


class Counts:
    def __init__(self, tree, fixed=()):
        self.tree = tree
        pins = dict(fixed)
        n = len(tree.children)
        self.cell,self.mass = [None]*n,[None]*n
        for i in reversed(range(n)):
            cell = {}
            row = []
            for j,t in enumerate(tree.offers[i]):
                size = 0
                if pins.get(i,j)==j:
                    size = prod(self.cell[c].get(s,0)
                                for c,s in zip(tree.children[i],t.child_states,strict=True))
                row.append(size)
                if size:
                    cell[t.state] = cell.get(t.state,0)+size
            self.cell[i],self.mass[i] = cell,row
        self.total = self.cell[0].get(tree.root,0)

    def unrank(self,i,state,index,labels):
        if not 0<=index<self.cell[i].get(state,0):
            raise IndexError("missing tree completion")
        word,path = 0,{}
        todo = [(i,state,index)]
        while todo:
            v,s,k = todo.pop()
            for j,t in enumerate(self.tree.offers[v]):
                if t.state != s:
                    continue
                if k>=self.mass[v][j]:
                    k -= self.mass[v][j]
                    continue
                path[v] = j
                word ^= labels[v][j]
                for child,child_state in zip(self.tree.children[v],t.child_states,strict=True):
                    k,digit = divmod(k,self.cell[child][child_state])
                    todo.append((child,child_state,digit))
                assert not k
                break
            else:
                raise ArithmeticError("tree index escaped the local count")
        return word,path

    def root_at(self,index,labels):
        return self.unrank(0,self.tree.root,index,labels)

    def increments(self,labels,h,rng):
        anchors = [{} for _ in self.cell]
        # Labels are zero outside the active prefix. Its complement is descendant-closed.
        for i in range(h):
            for s,total in self.cell[i].items():
                anchors[i][s] = self.unrank(i,s,rng.randrange(total),labels)[0]
        delta = []
        for i,menu in enumerate(self.tree.offers):
            row = [0]*len(menu)
            if i<h:
                for j,t in enumerate(menu):
                    if not self.mass[i][j]:
                        continue
                    value = anchors[i][t.state]^labels[i][j]
                    for c,s in zip(self.tree.children[i],t.child_states,strict=True):
                        value ^= anchors[c].get(s,0)
                    row[j] = value
            delta.append(tuple(row))
        return anchors[0][self.tree.root],tuple(delta)


class ParityCover:
    """XOR of transition cylinders. The caller proves degree k on attainable labels."""
    def __init__(self,tree,test,k,rng=None):
        if type(k) is not int or k<0:
            raise ValueError("expected a nonnegative degree")
        self.rng = SystemRandom() if rng is None else rng
        self.tree,self.k,self.test = tree,k,test
        self.labels = tree.labels()
        self.terms = []
        self.calls = 0
        h = len(tree.children)
        self.bound = sum((1<<i)*comb(h,i) for i in range(min(k,h)+1))
        self.base = Counts(tree)
        if self.base.total:
            self._split(self.base,(),self.labels,h,k,test)
        self.weight = sum(count for _,count in self.terms)

    def _split(self,table,pins,labels,h,k,test):
        self.calls += 1
        if k==0 or h==0:
            z = table.root_at(0,labels)[0] if h else 0
            if test(z):
                self.terms.append((pins,table.total))
            return
        root,delta = table.increments(labels,h,self.rng)
        if test(root):
            self.terms.append((pins,table.total))
        earlier = [(0,)*len(menu) for menu in self.tree.offers]
        for i in range(h):
            for j,x in enumerate(delta[i]):
                if not x:
                    continue
                fixed = pins+((i,j),)
                child = Counts(self.tree,fixed)
                if not child.total:
                    continue

                def diff(y,shift=x):
                    return test(root^y)^test(root^y^shift)
                self._split(child,fixed,earlier,i,k-1,diff)
            earlier[i] = delta[i]

    def overlap(self,path):
        return sum(all(path[i]==j for i,j in pins) for pins,_ in self.terms)

    def proposal(self):
        """One draw in the disjoint union, with exact cancellation and thinning."""
        if not self.weight:
            raise ValueError("empty target")
        k = self.rng.randrange(self.weight)
        for pins,size in self.terms:
            if k>=size:
                k -= size
                continue
            z,path = Counts(self.tree,pins).root_at(k,self.labels)
            m = self.overlap(path)
            if not m or (m&1)!=self.test(z):
                raise ArithmeticError("incorrect degree promise or transition cover")
            return z if m&1 and self.rng.randrange(m)==0 else None
        raise ArithmeticError("proposal index escaped cover")

    def draw(self):
        """Uniform on accepted derivations, returning the summed label and trial count."""
        trials = 0
        while True:
            z = self.proposal()
            trials += 1
            if z is not None:
                return z,trials

    def estimate(self,q,r):
        """Fresh covers, relative error 1/q and failure at most 2^-r with ideal random integers."""
        if not all(type(i) is int and i>=1 for i in (q,r)):
            raise ValueError("expected positive integers")
        if not self.weight:
            return Fraction(0)
        choices = (ParityCover(self.tree,self.test,self.k,self.rng) for _ in range(r+1))
        light = min(choices,key=lambda c:c.weight)
        trials = 6*light.bound*q*q*(r+2)
        hits = sum(light.proposal() is not None for _ in range(trials))
        return Fraction(light.weight*hits,trials)


def restored_tree(reader):
    """One derivation per complete original assignment. No external coupling metadata."""
    if not isinstance(reader,RestoredObservations) or not reader.points:
        raise ValueError("expected a nonempty checked restoration")
    net = reader.join.network
    offers,children = [None],[None]
    offset = reader.n if net else 0
    tails = reader.parameters-offset
    for i in range(tails):
        children.append(())
        offers.append((Choice(0,(),0),Choice(0,(),1<<(offset+i))))
    if net:
        stack = [len(net.cuts)-1]
        index = {}
        while stack:
            k = stack.pop()
            index[k] = len(children)
            cut = net.cuts[k]
            children.append(())
            menu = []
            for key,(count,payload) in net.cache[k].items():
                if cut.children:
                    menu.extend(Choice(key,(a,b),0) for _,a,b in payload)
                else:
                    group = net.inputs[next(iter(cut.sites))]
                    menu.extend(Choice(key,(),linear(group,payload.unrank_bits(i)))
                                for i in range(count))
            offers.append(tuple(menu))
            stack.extend(reversed(cut.children))
        for k,cut in enumerate(net.cuts):
            children[index[k]] = tuple(index[j] for j in cut.children)
    children[0] = tuple(range(1,tails+1))+((tails+1,) if net else ())
    offers[0] = (Choice(0,(0,)*tails+(((0,0),) if net else ()),0),)
    tree = Tree(tuple(children),tuple(offers),0)
    if Counts(tree).total!=reader.join.count():
        raise ArithmeticError("derivation count differs from the original signed count")
    return tree


class ConditionalParity:
    """Prepare a checked named parity sampler. A missing cover certifies the empty event."""
    def __init__(self,reader,labels,sign,rng=None):
        if sign not in (0,1):
            raise ValueError("expected binary target")
        self.labels,self.sign = tuple(labels),sign
        if not reader.labels.issuperset(self.labels):
            raise ValueError("unknown requested name")
        self.reader = reader
        self.cover = None
        if not reader.points:
            return
        tree = restored_tree(reader)

        @lru_cache(maxsize=8192)
        def test(z):
            return int(self.accepts(reader.entry(z)))
        private = not set(reader.join.summary.boundary).issuperset(self.labels)
        degree = reader.degree*(2 if private else 1)
        self.cover = ParityCover(tree,test,degree,rng)
        if bool(self.cover.weight)!=(sign in reader.outcomes(self.labels)):
            raise ArithmeticError("cover conflicts with affine support")

    def accepts(self,w):
        return sum(w[x] for x in self.labels)%2==self.sign

    def draw(self):
        if self.cover is None or not self.cover.weight:
            return None
        z,trials = self.cover.draw()
        word = self.reader.entry(z)
        if not self.accepts(word):
            raise ArithmeticError("a returned word violates the requested sign")
        return word,trials
