import sys
def primes_upto(m):
    sieve = [True]*(m+1); sieve[0]=sieve[1]=False
    for i in range(2,int(m**0.5)+1):
        if sieve[i]:
            for j in range(i*i,m+1,i): sieve[j]=False
    return [i for i in range(m+1) if sieve[i]]

P = primes_upto(2000000)  # need enough primes
def traj_hits_zero(n, max_steps=2000):
    v = n
    for i in range(max_steps):
        p = P[i] if i < len(P) else None
        if p is None: return None
        if p > v: v = v + p
        else: v = v - p
        if v == 0: return i+1
        if v < 0: return None
    return None

fails = []
for n in range(0, 2000):
    k = traj_hits_zero(n)
    if k is None: fails.append(n)
print("n in 0..1999 that do NOT reach 0 within 2000 steps:", fails[:50])
print("count:", len(fails))
