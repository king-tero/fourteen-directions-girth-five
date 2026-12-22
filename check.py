"""Exact finite comparison in Theorem 3. Run with Python 3."""

from math import isqrt


def bound(p, d, j):
    h, half = p - 1 - d, p // 2 - j

    def G(u):
        t = min(half, u)
        return t * (2*u + 1 - t)

    loss1 = (2*half - d)**2 // 4
    loss2 = (G(h-j) + G(j)) // 2 - 2*j*h
    C = half*half - max(loss1, loss2)
    return min(C, d*(d-1)//2) if d <= half+1 else C


def check():
    count, ties = 0, []
    for p in range(3, 80, 2):
        if any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        r = 2
        while p**(r-1) < 80:
            Q = p**r
            for d in range(p):
                for j in range(max(0, p//2-d), (p-1-d)//2+1):
                    C = bound(p, d, j)
                    a = 8 * ((p-1)*Q*(Q-d) + (Q-1)*C)**2
                    b = (p-1)**2 * Q * (2*Q-d)**3
                    gap = 6032412800*b - 6018307841*a
                    if C < 0 or gap < 0:
                        raise ValueError((p, r, d, j, C))
                    if gap == 0:
                        ties.append((p, r, d, j, C))
                    count += 1
            r += 1
    if count != 5621 or ties != [(13, 2, 9, 0, 30)]:
        raise ValueError((count, ties))
    print(count, ties)


if __name__ == "__main__":
    check()
