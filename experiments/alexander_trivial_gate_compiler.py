"""Bigelow's six-strand kernel word in the signed Fox and A5 coloring actions."""
from random import Random

from marked_twist_certificates import C, crossing, elements, table


def inverse(word):
    return tuple(-x for x in reversed(word))


def commutator(a,b):
    return a + b + inverse(a) + inverse(b)


def kernel_word():
    a, b = (4,-5,-2,1), (-4,5,5,2,-1,-1)
    return commutator(inverse(a) + (3,) + a, inverse(b) + (3,) + b)


def combine(terms):
    answer = {}
    for row, shift, sign in terms:
        for (i,k), value in row.items():
            key = (i,k+shift)
            answer[key] = answer.get(key,0) + sign*value
    return {key: value for key,value in answer.items() if value}


def fox(signs, word):
    # Coefficients (column, exponent) of each universal crossed derivation.
    signs = list(signs)
    rows = [{(j,0): 1} for j in range(len(signs))]
    for j in word:
        i = abs(j)-1
        x, y = rows[i:i+2]
        a, b = signs[i:i+2]
        if j > 0:
            rows[i:i+2] = [y, combine(((x,-b,1), (y,a-b,1), (y,-b,-1)))]
        else:
            rows[i:i+2] = [combine(((x,0,1), (x,b,-1), (y,a,1))), x]
        signs[i:i+2] = [b,a]
    return rows, signs


def act(colors, word):
    colors = list(colors)
    for j in word:
        i = abs(j)-1
        colors[i:i+2] = crossing(*colors[i:i+2], 1 if j > 0 else -1)
    return colors


def generated(colors):
    seen = {0}
    pending = [0]
    while pending:
        x = pending.pop()
        for c in colors:
            y = table[x][c]
            if y not in seen:
                pending.append(y)
                seen.add(y)
    return len(seen)


def group_positive(signs):
    signs = list(signs)
    word = []
    for target in range(signs.count(1)):
        pos = signs.index(1,target)
        while pos > target:
            signs[pos],signs[pos-1] = signs[pos-1],signs[pos]
            word.append(pos)
            pos -= 1
    return tuple(word)


def main():
    beta = kernel_word()
    assert len(beta) == 44
    test = [8,12,41,55,27,43]
    change = [12,43,12,30,11,43]
    assert generated(test) == 60 and act(test,beta) == change
    assert fox([1]*6,beta) == fox([1]*6,())
    # Start with alternating punctures. Transport the colored action, including
    # local coefficient signs, to a disk chart with six adjacent positive points.
    signs = [1,-1]*6
    shuffle = group_positive(signs)
    local = shuffle + beta + inverse(shuffle)
    assert fox(signs,local) == fox(signs,())
    paired = test + list(reversed(test))
    input_word = act(paired,inverse(shuffle))
    output_word = act(input_word,local)
    assert act(output_word,shuffle) == change + list(reversed(test))
    assert input_word != output_word
    rng = Random(195471)
    moved = generated_outside = 0
    for _ in range(240):
        colors = [rng.choice(C) for j in range(6)]
        moved += act(colors,beta) != colors
        generated_outside += generated(colors) == 60 and act(colors,beta) != colors
    # The rational Fox identity is exact above. Check its invariance under
    # braid conjugation that permutes positive and negative points in the chart.
    checks = 0
    for _ in range(30):
        chart = shuffle
        # A further block shuffle preserves the signs in the grouped coordinates.
        extra = tuple(rng.choice((1,-1,4,-4,7,-7,10,-10)) for _ in range(12))
        chart += extra
        assert fox(signs,chart + beta + inverse(chart)) == fox(signs,())
        checks += 1
    print(f"44-letter integral Fox identity, {checks} signed conjugates, "
          f"{moved}/240 moved six-tuples, {generated_outside} with an A5-generating exterior")
    print("witness permutations in zero-based one-line notation:",
          [elements[c] for c in test], "first output", elements[change[0]])


if __name__ == '__main__':
    main()
