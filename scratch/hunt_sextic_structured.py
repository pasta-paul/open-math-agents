import sys
P6 = 21**6
# 6th roots of unity mod 21^6
roots = []
for x in range(1, P6):
    if x % 3 and x % 7:
        if pow(x, 6, P6) == 1:
            roots.append(x)
    if len(roots) >= 60: break
print("roots found:", len(roots), file=sys.stderr)
SMAX = 2000  # summands up to 21*SMAX = 42000
six = [i**6 for i in range(1, SMAX + 1)]
# 2-sum hash set
two = set()
for i in range(len(six)):
    si = six[i]
    for j in range(i, len(six)):
        two.add(si + six[j])
print("2-sum table size:", len(two), file=sys.stderr)
FMAX = 300000  # f range slice (a < FMAX too)
found = []
for a in range(1, FMAX):
    if a % 3 == 0 or a % 7 == 0: continue
    for z in roots:
        f = (z * a) % P6
        if f <= a or f % 3 == 0 or f % 7 == 0: continue
        T = f**6 - a**6
        if T % P6: continue
        S = T // P6
        # S must be a sum of 4 sixth powers (each <= (21*SMAX)^6)
        # iterate the two largest, check the rest as a 2-sum
        for ei in range(len(six) - 1, -1, -1):
            e6 = six[ei]
            if e6 * 4 < S: break
            if e6 > S: continue
            R = S - e6
            for di in range(ei, -1, -1):
                d6 = six[di]
                if d6 > R: continue
                if is2 := (R - d6 in two):
                    found.append((a, f, ei + 1, di + 1))
                    print("CANDIDATE a=%d f=%d e'=%d d'=%d" % (a, f, ei + 1, di + 1), file=sys.stderr)
        if found: break
    if found: break
print("HUNT DONE: candidates:", len(found))
print("HUNT_RESULT:", found[:2] if found else "NONE")
