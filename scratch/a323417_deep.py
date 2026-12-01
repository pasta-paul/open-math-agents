import sys
sys.setrecursionlimit(10000)
def primes_upto(m):
    sieve = [True]*(m+1); sieve[0]=sieve[1]=False
    for i in range(2,int(m**0.5)+1):
        if sieve[i]:
            for j in range(i*i,m+1,i): sieve[j]=False
    return [i for i in range(m+1) if sieve[i]]

P = primes_upto(20000000)  # 20M -> ~1.27M primes
def traj_hits_zero(n, max_steps):
    v = n
    for i in range(max_steps):
        p = P[i]
        if p > v: v = v + p
        else: v = v - p
        if v == 0: return i+1
        if v < 0: return ('neg', i+1)
    return ('incomplete', max_steps)

# test the smallest failures with a long horizon
for n in [6, 16, 20, 24, 30, 42]:
    r = traj_hits_zero(n, len(P))
    print(f"n={n}: {r}")
