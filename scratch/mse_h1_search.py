import random
def is_probable_prime(n, rounds=30):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0: return n == p
    d = n - 1; r = 0
    while d % 2 == 0: d //= 2; r += 1
    for _ in range(rounds):
        a = random.randrange(2, n - 1)
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = pow(x, x, n)
            if x == n - 1: break
        else: return False
    return True

def primes_upto(n):
    sieve = [True]*(n+1); sieve[0]=sieve[1]=False
    for i in range(2,int(n**0.5)+1):
        if sieve[i]:
            for j in range(i*i,n+1,i): sieve[j]=False
    return [i for i in range(n+1) if sieve[i]]

fermat_hits = []   # composite M with M | 3^(M-1) - 1
strong_hits = []   # composite M with M | 3^q + 1
for q in primes_upto(400):
    if q <= 2: continue
    M = 2**q - 1
    if is_probable_prime(M): continue
    if pow(3, M - 1, M) == 1: fermat_hits.append(q)
    if pow(3, q, M) == M - 1: strong_hits.append(q)
print("composite M with M | 3^(M-1)-1 (H1 counterexamples), q<=400:", fermat_hits)
print("composite M with M | 3^q+1 (my derived necessary condition), q<=400:", strong_hits)
# also: which q satisfy M | 3^q + 1 at all (prime M included)?
allq = []
for q in primes_upto(200):
    if q <= 2: continue
    M = 2**q - 1
    if pow(3, q, M) == M - 1: allq.append(q)
print("q with 2^q-1 | 3^q+1 (any M), q<=200:", allq)
