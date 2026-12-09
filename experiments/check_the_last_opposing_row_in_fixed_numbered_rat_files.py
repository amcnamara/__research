"""Replay actual DRAT files after duplicating, deleting and restoring a single private row."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_adaptive_rup_pools_on_numbered_matching_permissions import co_graph
from check_fixed_rup_on_original_numbered_half_clique_prints import stock
from check_protected_private_rows_and_guarded_rat_support import fixed_files
from fixed_rup_proofs_on_numbered_triangle_free_residuals import make_fixed_rup, write_dimacs
from width_three_consequences_of_numbered_clique_panels import public_host


def small_rup(deck, goal):
    assign = {abs(l):int(l<0) for l in goal}
    while True:
        forced = set()
        for r in deck:
            if any(abs(l) in assign and assign[abs(l)]==(l>0) for l in r):
                continue
            waiting = [l for l in r if abs(l) not in assign]
            if not waiting:
                return True
            if len(waiting)==1:
                forced.add(waiting[0])
        if any(-l in forced for l in forced):
            return True
        if not forced:
            return False
        assign.update({abs(l):int(l>0) for l in forced})


def small_rat(deck, literal):
    if small_rup(deck,[literal]):
        return True
    return all(small_rup(deck,[literal,*(l for l in r if l!=-literal)])
               for r in deck if -literal in r and literal not in r)


def score_repair(cnf, word, *, expected_rows=728336):
    digest = sha256()
    total = 0
    with cnf.open('rb') as src:
        hdr = src.readline()
        digest.update(hdr)
        names,rows = map(int,hdr.split()[-2:])
        assert len(word)==names+1
        for line in src:
            digest.update(line)
            a,b,c,zero=map(int,line.split())
            assert zero==0 and any(word[abs(l)]==(l>0) for l in (a,b,c))
            total+=1
    assert rows==total==expected_rows
    return digest.hexdigest(),total


def run(checker, directory):
    host=public_host(8)
    z,a,b,c,pad,w,_,proofs,unguarded=fixed_files(host,directory)
    assert (z,a,b,c)==(978,283690,283691,283692) and set(w)=={-a,b,c}
    tail=proofs["denied-private"].read_bytes().split(b'\n',2)[-1]
    assert tail.count(b'\n')==122253 and tail.endswith(b'0\n')
    def spell(op,row):
        return (("d " if op=='d' else "")+" ".join(map(str,(*row,0)))+"\n").encode()
    w=tuple(w)
    add=spell('+',w[::-1])
    delete=spell('d',w)
    switch_deletions=spell('d',(-z,a,b))+spell('d',(-z,-a,b))
    without_switch={}
    for label,steps in (
        ('removed',delete),('restored-prefix',delete+spell('+',(-a,b,c))),
        ('restored-pivot',delete+spell('+',(-a,b,c))+spell('+',(a,)))):
        path=directory/('unconditional-'+label+'.drat')
        if label=='removed':
            steps+=spell('+',(a,))
        path.write_bytes(switch_deletions+steps+tail)
        without_switch[label]=path
    variants={}
    for label,commands,live in (
        ('retained',add+delete,1),('last',add+delete+delete,0),
        ('restored',delete+add,1)):
        # Re-adding after loss of the last copy need not be RUP or RAT. Use a
        # restoration only when it is actually admissible on the given input.
        proof=directory/(label+'.drat')
        proof.write_bytes(commands+spell('+',(a,))+tail)
        variants[label]=(proof,live)
    counts=Counter()
    for missing,repair in ((False,False),(True,False),(True,True),(False,True)):
        board=(0x111 ^ int(repair)) | (int(missing)<<1)
        graph=co_graph(3,board)
        target=directory/f'input-{board}.cnf'
        write_dimacs(target,host,graph)
        deck=[*pad,(-z,a if missing else -a,b)]
        outcomes={}
        for label,(proof,live) in variants.items():
            dynamic=list(deck)
            if not live:
                dynamic.remove(w)
            assert not small_rup(dynamic,(a,))
            assert small_rat(dynamic,a) == (missing and not live)
            result,log=stock(checker,target,proof,('-f','-I'))
            assert result == (missing and not repair and not live), (missing,repair,label,log[-8:])
            outcomes[label]=result
            counts['stock']+=1
            if label=='last' and missing and not repair:
                rup,_=stock(checker,target,proof,('-f','-I','-U'))
                assert not rup and any("1 RAT lemmas in core" in s for s in log)
                counts['stock']+=1
        if not repair:
            for name,path in without_switch.items():
                result,log=stock(checker,target,path,('-f','-I'))
                assert result==(name!='restored-pivot'),(name,log[-10:])
                if name=='restored-pivot':
                    assert any("failed at proof line 4 " in x for x in log) and any(str(a)+" 0" in x for x in log if "proof pivot failed" in x)
                counts['stock']+=1
                outcomes['unconditional-'+name]=result
            for path,pure in ((unguarded,False),(unguarded,True),(proofs['denied-product'],False)):
                options=('-f','-I','-U') if pure else ('-f','-I')
                value,log=stock(checker,target,path,options)
                expected = missing if pure or path!=unguarded else True
                assert value==expected,(log[-8:],expected)
                counts['stock']+=1
                outcomes[path.stem+('-rup' if pure else '')]=value
        else:
            pairs=list(combinations(range(8),2))
            clique=next(t for t in combinations(range(8),4) if all(graph[pairs.index(e)] for e in combinations(t,2)))
            word=host.lift({u+1 for u in clique})
            word.extend(bytes(3*len(pairs)))
            assert all(word[j]==0 for j in (a,b,c))
            digest,read=score_repair(target,word)
            counts['positive literal evaluations']+=read
            print("literal repair",board,clique,digest[:16],read,flush=True)
        print("missing, repair, full stock results",missing,repair,outcomes,flush=True)
    print("independent literal checks",dict(counts),flush=True)
    complementary_files(host,checker,directory,spell)


def complementary_files(host,checker,directory,spell):
    edges=list(combinations(range(8),2))
    packets=list(host.printed_permissions([1]*len(edges)))
    banks=[]
    for i,j in product(range(3),repeat=2):
        idx=edges.index((i,3+j))
        a=len(host.fields)+1+3*idx
        banks.append((host.permissions[idx],a,a+1,a+2))
        assert frozenset((-a,a+1,a+2)) in {frozenset(r) for r in packets[8*idx:8*idx+7]}
    all_files=[]
    tail=make_fixed_rup(8,forbidden_size=4).drat()
    fresh=len(host.fields)+3*len(edges)+1
    for k,D in enumerate(({0,4,8},{1,2,3,5,6,7})):
        ops=[]
        def derive_zeros(a,b):
            for row in ((-a,-b),(-a,b),(-a,),(a,-b),(-b,)):
                ops.append(('+',row))
        z,a,b,c=banks[k]
        derive_zeros(a,b)
        ops.extend((('+',(fresh,z)),('+',(-z,))))
        for pos in sorted(D):
            _,a,b,c=banks[pos]
            derive_zeros(a,b)
            ops.extend((('d',(-a,b,c)),('+',(a,-b,c))))
        file=directory/f'complementary-{k}.drat'
        file.write_bytes(b"".join(spell(op,row) for op,row in ops)+tail)
        original_w={frozenset((-a,b,c)):i for i,(_,a,b,c) in enumerate(banks)}
        live={v:1 for v in original_w}
        exposed=set()
        priv={a:frozenset((-a,b,c)) for _,a,b,c in banks}
        for line in file.read_bytes().splitlines():
            body=line.split()
            deletion=body[0]==b'd'
            row=tuple(map(int,body[int(deletion):-1]))
            key=frozenset(row)
            if not deletion and row and row[0] in priv and not live[priv[row[0]]]:
                exposed.add(original_w[priv[row[0]]])
            if key in live:
                live[key]=max(0,live[key]+(-1 if deletion else 1))
        assert exposed==D
        all_files.append(file)
    mask_counts=Counter()
    for pi in permutations(range(3)):
        board=sum(1<<(3*i+j) for i,j in enumerate(pi))
        cnf=directory/f'perm-{board}.cnf'
        write_dimacs(cnf,host,co_graph(3,board))
        answers=[]
        for k,file in enumerate(all_files):
            value,log=stock(checker,cnf,file,('-f','-I'))
            assert value==(pi[0]==k),(k,pi,log[-12:])
            answers.append(value)
        mask_counts[tuple(answers)]+=1
    assert set(mask_counts.values())=={2} and len(mask_counts)==3
    print("actual files with complementary exposures on all six minimal negatives",dict(mask_counts),flush=True)
    changed_pivots(host,checker,directory,spell,tail)


def changed_pivots(host,checker,directory,spell,all_lines):
    edges=list(combinations(range(8),2))
    selected=[edges.index((0,4)),edges.index((1,5))]
    products=[host.permissions[i] for i in selected]
    z,t=products
    variables=set(products)
    body=[r for r in host.clauses if any(abs(l) in variables for l in r)]
    enabled=[]
    for idx,zsite in zip(selected,products,strict=True):
        a=len(host.fields)+1+3*idx
        enabled.append((-zsite,-a,a+1))
    prefix=b"".join(spell("d",r) for r in [*body,*enabled])
    suffix=b"".join(line for line in all_lines.splitlines(keepends=True)
                    if not any(abs(int(l)) in variables for l in line.split()))
    outputs=[]
    for order in ((z,t),(t,z)):
        file=directory/f"first-{order[0]}.drat"
        file.write_bytes(prefix+spell("+",order)+suffix)
        outputs.append(file)
    assert len(body)==14
    reports=Counter()
    for missing1,missing2 in product(range(2),repeat=2):
        board=0x111|(missing1<<1)|(missing2<<5)
        cnf=directory/f"joint-{board}.cnf"
        write_dimacs(cnf,host,co_graph(3,board))
        for order,(file,first,second) in enumerate(zip(outputs,(missing1,missing2),(missing2,missing1),strict=True)):
            result,log=stock(checker,cnf,file,('-f','-I'))
            assert result == (not first or not second),(order,board,log[-12:])
            warned=any('WARNING: RAT check on proof pivot failed' in x for x in log)
            assert warned==bool(first),(board,order,warned)
            if result and first:
                assert any('1 RAT lemmas in core' in x for x in log)
                reports['alternate']+=1
            elif result:
                reports['written']+=1
            else:
                reports['none']+=1
            pure,_=stock(checker,cnf,file,('-f','-I','-U'))
            assert not pure
        graph=co_graph(3,board^1)
        positive=directory/f'joint-positive-{board}.cnf'
        write_dimacs(positive,host,graph)
        word=host.lift({1,2,3,4})
        word.extend(bytes(3*len(edges)))
        _,count=score_repair(positive,word)
        reports['positive rows']+=count
        valid,_=stock(checker,positive,outputs[0],('-f','-I'))
        assert not valid
    assert reports=={'alternate':2,'written':4,'none':2,'positive rows':2913344}
    print('one raw clause, two possible pivots verified on original files',dict(reports),flush=True)


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--checker',type=Path,required=True)
    args=parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(args.checker,Path(tmp))
