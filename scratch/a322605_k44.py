exec(open('scratch/a322605_check.py').read().split("claimed =")[0])
# failing u for each k <= 44 not in the claimed set
claimed = {2,3,4,5,6,7,8,9,10,12,14,17,19,24,29,34,39,44}
for k in range(0, 45):
    if k in claimed: continue
    lo = (k + 1) // 2
    us = [u for u in U if lo <= u < k]
    bad = [u for u in us if (k - u) not in Uset]
    if not us:
        print(f"k={k}: EMPTY range (vacuous P)")
    else:
        u = bad[0]
        print(f"k={k}: failing u={u} (k-u={k-u} not Ulam; u in range: k<=2u is {k<=2*u}, u<k is {u<k})")
