import random
def is_probable_prime(n, rounds=20):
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

hits = []
for q in primes_upto(300):
    if q <= 2: continue
    p = 2**q - 1
    if is_probable_prime(p): continue          # p is (probably) prime -> hypothesis vacuous
    if pow(3, p - 1, p) == 1:                  # p | 3^(p-1) - 1  -> hypothesis fires on a composite
        hits.append(q)
        print(f"HIT: q={q} p=2^{q}-1 composite but 3^(p-1)==1 (mod p)")
print("hits among q<=300:", hits)
