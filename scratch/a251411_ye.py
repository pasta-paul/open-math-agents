import math
# A098550 Yellowstone permutation (REAL rule from OEIS %N):
# a(n) = smallest number not occurring earlier having at least one common
# factor with a(n-2), but NONE with a(n-1).  a(1..3) = 1,2,3.
N = 5000
a = [0]*(N+1)
a[1], a[2], a[3] = 1, 2, 3
used = {1,2,3}
for n in range(4, N+1):
    p2, p1 = a[n-2], a[n-1]
    cand = 1
    while cand in used or not (math.gcd(cand,p2) > 1 and math.gcd(cand,p1) == 1):
        cand += 1
    a[n] = cand
    used.add(cand)
fixed = [k for k in range(1,N+1) if a[k]==k]
print("first 25 terms:", a[1:26])
print("fixed points k<=%d: %s" % (N, fixed))
print("a(12)=%d a(50)=%d a(86)=%d" % (a[12],a[50],a[86]))
print("a(11)=%d a(13)=%d a(49)=%d a(51)=%d a(85)=%d a(87)=%d" % (a[11],a[13],a[49],a[51],a[85],a[87]))
