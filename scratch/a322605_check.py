# A322605: k such that ALL k-u are Ulam (A002858) for every Ulam u in [k/2, k)
# Ulam: a(1)=1, a(2)=2; a(n) = smallest int > a(n-1) expressible as a sum of two
# DISTINCT earlier Ulam numbers in EXACTLY ONE way.
def ulam(N):
    U = [1, 2]
    inU = {1: True, 2: True}
    n = 3
    while U[-1] < N:
        # count representations of n as u+v, u<v, both in U
        reps = 0
        for i in range(len(U)):
            a = U[i]
            if 2*a >= n: break
            b = n - a
            if b > a and inU.get(b):
                reps += 1
                if reps > 1: break
        if reps == 1:
            U.append(n); inU[n] = True
        n += 1
    return U, inU

U, inU = ulam(100000)
Uset = set(U)
def P(k):
    # u in U with k/2 <= u < k  => all k-u in U
    lo = (k + 1) // 2  # smallest int >= k/2
    us = [u for u in U if lo <= u < k]
    if not us: return True  # vacuous range
    return all((k - u) in Uset for u in us)

claimed = {2,3,4,5,6,7,8,9,10,12,14,17,19,24,29,34,39,44}
mism = []
for k in range(1, 2001):
    if P(k) != (k in claimed):
        mism.append(k)
print("MISMATCHES k<=2000:", mism if mism else "NONE — claimed set matches exactly")
# show which k in (44,200] satisfy P (should be none per conjecture)
extra = [k for k in range(45, 201) if P(k)]
print("P holds for k in (44,200]:", extra if extra else "NONE")
# structure: for each k in 45..60, the failing u (first u with k-u not in U)
for k in range(45, 61):
    lo = (k + 1) // 2
    us = [u for u in U if lo <= u < k]
    bad = [u for u in us if (k - u) not in Uset]
    print(f"k={k}: range={us} failing_u={bad[:3]} (k-u={[k-u for u in bad[:3]]})")
