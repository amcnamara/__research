"""Certify individual errors against a hidden row matching and round actual signed loss."""

from collections import defaultdict
from itertools import chain,combinations
from math import prod

from affine_selector_fourier_groups import affine_space
from matching_errors_in_four_lift_quartets import native_extension_from_literals
from residual_loss_after_xor_extraction import PacketSystem, walsh_eighths


def coverable(clauses,used=0):
    """Can one alternate error per root site meet every Pasch in this list?"""
    if not clauses:
        return True
    for slot,edge in enumerate(clauses[0]):
        if not (used>>slot)&1:
            left = [triple for triple in clauses if triple[slot]!=edge]
            if coverable(left,used|(1<<slot)):
                return True
    return False


class PaschRepair:
    def __init__(self,rows):
        self.rows = tuple(tuple(row) for row in rows)
        if not self.rows or any(len(row)!=3 or any(type(x) is not int or not x for x in row)
                                or len(set(map(abs,row)))!=3 for row in self.rows):
            raise ValueError("expected a nonempty list of proper signed triples")
        self.names = sorted({abs(x) for row in self.rows for x in row})
        rank = {v:i for i,v in enumerate(self.names)}
        self.letters = [2*rank[abs(x)]+(x<0) for row in self.rows for x in row]
        self.size = len(self.rows)
        self.scopes = [tuple(sorted(rank[abs(x)] for x in row)) for row in self.rows]
        self.masks = [sum(1<<x for x in scope) for scope in self.scopes]
        self.rhs = [1^(sum(x<0 for x in row)&1) for row in self.rows]
        self.by_mask = {mask:j for j,mask in enumerate(self.masks)}
        if len(self.by_mask)!=self.size:
            raise ValueError("each unsigned triple must appear once")
        self.at_site = defaultdict(list)
        self.at_pair = defaultdict(list)
        for j,scope in enumerate(self.scopes):
            for v in scope:
                self.at_site[v].append(j)
            for pair in combinations(scope,2):
                self.at_pair[pair].append(j)

    def pasches(self,j):
        x,y,z = self.scopes[j]
        root = self.masks[j]
        answer = []
        for a in self.at_site[x]:
            ma = self.masks[a]
            if (ma&root)!=(1<<x):
                continue
            for v in self.scopes[a]:
                if v==x:
                    continue
                for b in self.at_pair.get((min(v,y),max(v,y)),()):
                    mb = self.masks[b]
                    if (mb&root)!=(1<<y) or (ma&mb)!=(1<<v):
                        continue
                    c = self.by_mask.get(root^ma^mb)
                    if c is not None:
                        answer.append((a,b,c))
        return answer

    def correct(self):
        certified = {}
        for j in range(self.size):
            checks = self.pasches(j)
            if not coverable(checks):
                bad = all(self.rhs[j]^self.rhs[a]^self.rhs[b]^self.rhs[c] for a,b,c in checks)
                certified[j] = int(bad)
        return certified

    def extends_boundary(self,group,private,forms):
        """Test the kernel projection inclusion for every possible core displacement at once."""
        pivots = {}
        for j in group:
            mask = transfer = 0
            for v in self.scopes[j]:
                if v in private:
                    mask |= 1<<v
                else:
                    transfer ^= forms[v]>>1
            while mask:
                key = mask.bit_length()
                if key not in pivots:
                    pivots[key] = mask,transfer
                    break
                old,right = pivots[key]
                mask ^= old
                transfer ^= right
            if not mask and transfer:
                return False
        return True

    def matching_factors(self,corrected):
        equations = tuple((self.masks[j],self.rhs[j]^bad) for j,bad in corrected.items())
        affine = affine_space(len(self.names),equations)
        if affine is None:
            raise ValueError("the Pasch-corrected row equations are inconsistent")
        word = sum((form&1)<<i for i,form in enumerate(affine[1]))
        errors = [j for j,bad in corrected.items() if bad]
        occupied = 0
        for j in errors:
            if self.masks[j]&occupied:
                raise ValueError("the certified errors collide")
            occupied |= self.masks[j]
        fixed = {v for j in corrected for v in self.scopes[j]}
        unseen = set(range(self.size))-corrected.keys()
        factors = []
        while unseen:
            group = [unseen.pop()]
            sites = set()
            for j in group:
                for v in self.scopes[j]:
                    if v in sites:
                        continue
                    sites.add(v)
                    for k in self.at_site[v]:
                        if k in unseen:
                            unseen.remove(k)
                            group.append(k)
            private = tuple(sorted(sites-fixed))
            if len(private)>max(8,self.size.bit_length()):
                raise ValueError("an unresolved component exceeds the polynomial enumeration budget")
            if not self.extends_boundary(group,set(private),affine[1]):
                raise ValueError("a free core displacement does not extend across this component")
            options = set()
            for pattern in range(1<<len(private)):
                trial = word^sum(((pattern>>i)&1)<<v for i,v in enumerate(private))
                local = [j for j in group if (trial&self.masks[j]).bit_count()%2!=self.rhs[j]]
                used = occupied
                for j in local:
                    if self.masks[j]&used:
                        break
                    used |= self.masks[j]
                else:
                    options.add(tuple(sorted(local)))
            if not options:
                raise ValueError("the fixed boundary has no disjoint-error completion")
            factors.append(tuple(sorted(options)))
        return tuple(sorted(errors)),tuple(factors)

    def affine_explanation(self,errors):
        marked = frozenset(errors)
        equations = tuple((mask,rhs^(j in marked))
                          for j,(mask,rhs) in enumerate(zip(self.masks,self.rhs)))
        model = PacketSystem(tuple(self.names),equations,frozenset(),self.rows)
        affine = model.coordinates()
        assert affine is not None
        return affine

    def uniform_explanation(self,rng):
        """Uniform matching list and raw explanation when the checked component tests succeed."""
        forced,factors = self.matching_factors(self.correct())
        errors = tuple(sorted(chain(forced,*(rng.choice(part) for part in factors))))
        dimension,forms = self.affine_explanation(errors)
        parameters = rng.getrandbits(dimension)
        word = {v:(f&1)^((parameters&(f>>1)).bit_count()%2) for v,f in forms.items()}
        count = prod(map(len,factors))
        return word,errors,count,count<<dimension

    def word(self):
        corrected = self.correct()
        forced,factors = self.matching_factors(corrected)
        errors = tuple(sorted(chain(forced,*(part[0] for part in factors))))
        dimension,forms = self.affine_explanation(errors)
        coefficients = walsh_eighths(self.rows,forms)
        mean_eighths = coefficients.get(0,0)
        # A character first contributes to conditional expectation when its last bit is fixed.
        ending = [[] for _ in range(dimension)]
        for mask,weight in coefficients.items():
            if mask:
                ending[mask.bit_length()-1].append((mask,weight))
        parameters = 0
        for i,terms in enumerate(ending):
            zero = sum(weight*(1-2*((mask&parameters).bit_count()%2)) for mask,weight in terms)
            if zero>0:
                parameters |= 1<<i
        values = {v:(form&1)^((parameters&(form>>1)).bit_count()%2) for v,form in forms.items()}
        loss = sum(all(values[abs(x)]==(x<0) for x in row) for row in self.rows)
        assert 8*loss<=mean_eighths
        return values,{"loss":loss,"matching":errors,"list_count":prod(map(len,factors)),
                       "mean_eighths":mean_eighths,"certified":len(corrected),
                       "certified_errors":sum(corrected.values())}

    def native_extension(self,named_word,decorated):
        return native_extension_from_literals(self.names,self.letters,named_word,decorated)
