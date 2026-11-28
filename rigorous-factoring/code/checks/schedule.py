"""Check the sharp screening bound and a finite schedule with rational arithmetic."""
from fractions import Fraction as F
from math import isqrt

L, U, base = F(17, 60), F(5, 9), F(19, 20)
w = [F(753, 1000) + i * F(301, 127000) for i in range(128)]
z = [value**2 / 2 for value in w]
a = [F(16, 3) * (right - left) for left, right in zip(w, w[1:])]
a.append((1 - sum(size * weight for size, weight in zip(z, a))) / z[-1])


def sqrt_bounds(r, digits=16):
    scale = 10**digits
    s = isqrt((r.numerator * scale**2) // r.denominator)
    return F(s, scale), F(s + 1, scale)


def ceil_degree(n):
    denominator = 64 * n.bit_length()
    lower = (27 * n + denominator - 1) // denominator
    x = 1 << ((lower.bit_length() + 2) // 3)
    while True:
        nxt = (2 * x + lower // (x*x)) // 3
        if nxt >= x:
            break
        x = nxt
    x += x**3 < lower
    x += x % 2 == 0
    assert denominator * (x - 2)**3 < 27*n <= denominator * x**3
    return x


def integer_schedule(n):
    d = ceil_degree(n)
    bits = (n - 1)//2 - 2
    t = d * n.bit_length()
    old_count = (9*d + 9)//10
    old_top = (n-5)//(2*old_count) - 1
    e_base = (19*t + 14)//15
    e_box = (153*old_top + 247*e_base + 299)//300
    previous = e_box
    for zi, ai in zip(z, a):
        e = int(zi*n/d)
        low = (4095*e + 4095)//4096
        assert previous < low < e < old_top < 2*e_box
        ell = int(zi*ai*bits)
        ki = (ell + e - 1)//e
        b = ki.bit_length()
        k = ki + (ki+b-1)//b
        s = k*e - ell
        j = 2*(s+k)//k
        assert s <= k*j//2 <= s+k and 2*b*(j+1) >= e
        assert e-j-1 >= low
        previous = e


def main():
    assert all(ai > 0 for ai in a) and sum(x*y for x,y in zip(z,a)) == 1
    bot = F(4095,4096)
    assert L < bot*z[0] and z[-1] < U
    assert all(x < bot*y for x,y in zip(z,z[1:]))
    rows = [base + sum(a[i:])/4 + 4*wi/3 for i,wi in enumerate(w)]
    dual = base + (F(1,4) + sum((hi-lo)*4*wi/3 for lo,hi,wi in zip([0]+z[:-1],z,w)))/z[-1]
    assert set(rows) == {dual}
    sL, sU = sqrt_bounds(2*L), sqrt_bounds(2*U)
    opt = [base + 1/(4*U) + F(4,9)*(2*sU[k] + L*sL[k]/U) for k in (0,1)]
    assert F('2.5075996265157') < opt[0] < opt[1] < F('2.5075996265159')
    assert F(4,9)*(U*sU[1] - L*sL[0]) < F(1,4)
    assert opt[0] > base + 4*sU[1]/3
    raw = base + F(43,40) + F(5926,12255)
    hlow, hhigh = sqrt_bounds(F(40,81)*F(51,430))
    alg = base + F(43,40)
    assert dual < raw < alg + 2*hlow
    assert F('2.50902561132684') < alg + 2*hlow <= alg + 2*hhigh < F('2.50902561132686')
    slack = F(1,10000)
    assert raw+2*slack < F('2.510')
    assert alg+2*slack+(2+slack)*hhigh < F('2.510')
    assert dual+slack+2*slack*w[-1]/3 < F('2.510')
    assert raw+slack < F('2.508658')
    assert alg+slack+(2+slack)*hhigh < F('2.509150')
    assert dual+2*slack*w[-1]/3 < F('2.508626')
    # Integer certificates for the two backend rows and the cap union constant.
    assert base*F(5,2)==F('2.375')
    assert 3**475 < 2**753  # log2(3) < 753/475
    assert base*(1+F(753,475)) <= F('2.456')
    for exp in (30000, 32768, 49152):
        for delta in (-1, 1):
            integer_schedule((1 << exp) + delta)
    print('768 integer band checks, 128 equal private rows and positive weights')
    print('private infimum %.12f to %.12f' % (float(opt[0]),float(opt[1])))
    print('finite private %.12f, raw %.12f, algebraic %.12f' % (float(dual),float(raw),float(alg+2*hhigh)))
    print('fixed positive slack upper coefficient 2.510')


if __name__ == '__main__':
    main()
