"""Independent finite checks of the Baril / Weiner conjecture. Python 3.9+."""
from itertools import permutations
from math import factorial


def extendible(p):
    """Mark the two inversions covered by each copy of 231."""
    need = {(i, j) for j, x in enumerate(p)
            for i in range(j) if p[i] > x}
    for k, z in enumerate(p):
        for j in range(1, k):
            if p[j] <= z:
                continue
            for i in range(j):
                if z < p[i] < p[j]:
                    need.discard((i, k))
                    need.discard((j, k))
    return not need


def legal_code(p):
    """Use the forbidden pair of letters in the inversion sequence."""
    d = [sum(y > x for y in p[:j]) for j, x in enumerate(p)]
    for i, a in enumerate(d):
        for b in d[i + 1:]:
            if b <= a:
                break
            if b == a + 1:
                return False
    return True


def hanna(N):
    """Signed OEIS A101897, computed directly from its recurrence."""
    T = [[1]]
    for n in range(1, N + 1):
        row = [0] * (n + 1)
        for k in range(1, n + 1):
            row[k] = sum(v * T[j + k - 1][k - 1]
                         for j, v in enumerate(T[n - k]))
        row[0] = -sum(row)
        T.append(row)
    return T


def last_zero(N):
    """Independent count by decomposing a code at its last zero."""
    F = [[1]]
    for n in range(1, N + 1):
        row = []
        for k in range(n + 1):
            total = F[n - 1][k - 1] if k else 0
            for j in range(k, n):
                tail = F[n - 2][j - 1] if j else int(n == 1)
                total += F[j][k] * tail
            row.append(total)
        F.append(row)
    return F


if __name__ == "__main__":
    T, F = hanna(100), last_zero(100)
    for n, row in enumerate(T):
        for k, entry in enumerate(row):
            if entry != (-1) ** (n - k) * F[n][k]:
                raise AssertionError((n, k, entry, F[n][k]))
    print("All 5151 triangle entries agree through row 100.")
    checked = 0
    for n in range(10):
        count = 0
        for p in permutations(range(1, n + 1)):
            ok = extendible(p)
            if ok != legal_code(p):
                raise AssertionError(p)
            count += ok
            checked += 1
        if count != abs(T[n][0]):
            raise AssertionError((n, count))
        print(f"n = {n}: {count} avoiders out of {factorial(n)}")
    print(f"Checked {checked} permutations in total.")
