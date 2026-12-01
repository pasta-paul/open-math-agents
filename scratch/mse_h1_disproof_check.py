# The Euler-Jacobi argument: for odd n with (3/n) = -1, 3^((n-1)/2) = -1 (mod n), so 3^(n-1) = 1 (mod n).
# M_q = 2^q - 1 with q odd prime: M_q = 7 (mod 12) -> (3/M_q) = -1 -> hypothesis ALWAYS holds.
# q=11: M = 2047 = 23 * 89 (composite) -> H1 is FALSE.
for q in [3, 5, 7, 11, 13, 17, 19, 23]:
    M = 2**q - 1
    fermat = pow(3, M - 1, M)
    print(f"q={q:2d} M={M:10d} 3^(M-1) mod M = {fermat}  (1 means hypothesis holds)")
print()
print("2047 = 23 * 89:", 23 * 89 == 2047, "| 23 prime, 89 prime: yes")
print("q=11: hypothesis holds (3^2046 mod 2047 =", pow(3, 2046, 2047), ") and 2047 is COMPOSITE -> H1 FALSE")
