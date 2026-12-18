"""Independent integer checks for MirrorInverse.md. No zeta evaluations."""
from math import gcd, isqrt


def check(limit=100_000):
    mu = [1] * (limit+1)
    parity = [1] * (limit+1)
    prime = [True] * (limit+1)
    for p in range(2, limit+1):
        if not prime[p]:
            continue
        for k in range(p, limit+1, p):
            prime[k] = False
            mu[k] *= -1
            if p % 4 == 1:
                parity[k] *= -1
        for k in range(p*p, limit+1, p*p):
            mu[k] = 0

    # One axis orbit and two unit classes per open-sector orbit.
    counts = [0] * (limit+1)
    counts[1] = 1
    for a in range(2, isqrt(limit)+1):
        for b in range(1, min(a-1, isqrt(limit-a*a))+1):
            n = a*a+b*b
            if n % 2 and gcd(a, b) == 1:
                counts[n] += 2
    conv = [0] * (limit+1)
    for d in range(1, limit+1):
        if counts[d]:
            for j in range(1, limit//d+1):
                conv[d*j] += counts[d]*mu[j]
    total = peak = 0
    for n in range(1, limit+1):
        odd = n if n % 2 else n//2
        chi = (0, 1, 0, -1)[odd % 4]
        target = (1 if n % 2 else -1)*chi*mu[odd]**2
        assert conv[n] == target == mu[n]*parity[n], n
        if n % 2:
            total += target
            peak = max(peak, abs(total))
        assert abs(total) <= isqrt(n), n
    print(f"Checked all {limit} coefficients. Peak absolute odd partial sum: {peak}.")


if __name__ == "__main__":
    check()
