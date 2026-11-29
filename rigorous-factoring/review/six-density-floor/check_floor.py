"""Check Appendix A in centred coordinates. Run with python3 -I check_floor.py."""
from math import ceil, cos, exp, fsum, log, pi, sin, sqrt

LAMBDA = 0.75
SIGMA = 1 / 3
PHI_DERIVATIVE = 2
FLOOR = 1 / 8


def parameters(log_x):
    d = log(log_x)
    centre = log_x - log(2)
    log_y = LAMBDA * sqrt(log_x * d)
    k = ceil((1 + 2 / d) * centre / log_y)
    a = centre / k
    w = a / d
    assert a + w <= log_y and k >= 1
    return k, w


def characteristic(t, factors):
    """Fourier transform of a finite sum of independent dyadic uniforms."""
    product = 1.0
    for _ in range(factors):
        t *= 0.5
        product *= sin(t) / t
    return product


def fourier_check(k, w, padding=1, factors=48):
    # Period 2H exceeds the full support length 2k of the centred, unscaled sum.
    half_period = k + padding
    assert max(3 / w, SIGMA * sqrt(k)) < half_period
    step = pi / half_period
    modes = ceil(8 / step)
    while True:
        cutoff = modes * step
        # |char(t)| <= 8/t^2. Bound both Fourier series tails by integrals.
        common = (8 / cutoff**2)**k / pi
        density_tail = common * cutoff / (2 * k - 1)
        slope_tail = common * cutoff**2 / (2 * k - 2)
        if max(sqrt(k) * density_tail, slope_tail) < 1e-16:
            break
        modes *= 2

    ts = [n * step for n in range(1, modes + 1)]
    weights = [characteristic(t, factors)**k / half_period for t in ts]
    density = 0.5 / half_period + fsum(
        c * cos(t * (3 / w)) for t, c in zip(ts, weights)
    )
    # A derivative at one standard deviation gives a lower estimate of the sup.
    probe = SIGMA * sqrt(k)
    slope_at_probe = abs(fsum(t * c * sin(t * probe) for t, c in zip(ts, weights)))
    # Triangle inequality works over the entire line. Include both truncations.
    # A single omitted sinc product differs from 1 by <= t^2 4^(-factors)/18.
    dyadic_slope_error = modes / half_period * k * cutoff**3 * 4.0**(-factors) / 18
    slope_upper = fsum(t * abs(c) for t, c in zip(ts, weights)) + slope_tail + dyadic_slope_error
    return sqrt(k) * density, slope_at_probe / PHI_DERIVATIVE, slope_upper / PHI_DERIVATIVE


def gaussian(k, w):
    spread = SIGMA * sqrt(k)
    scaled_density = exp(-0.5 * (3 / (w * spread))**2) / (SIGMA * sqrt(2 * pi))
    slope_fraction = exp(-0.5) / (sqrt(2 * pi) * spread**2 * PHI_DERIVATIVE)
    return scaled_density, slope_fraction


def main():
    print("Fourier convolution. F = w sqrt(k) f(L+3). Floor = 0.125 when w >= 24.")
    print("Slope fractions are relative to 2/w^2. CLT columns are approximations.")
    print("log(X)       k          w         F     F/floor   slope-probe   slope-upper      CLT-F")
    for log_x in (32, 100, 1000, 10000, 100000, 1000000, 100000000, 100000000000):
        k, w = parameters(log_x)
        values = fourier_check(k, w)
        repeat = fourier_check(k, w, padding=k + 2, factors=54)
        # Probe and endpoint are point evaluations. Triangle majorants may depend on period.
        assert max(abs(values[i] - repeat[i]) for i in (0, 1)) < 2e-10
        density, probe, upper = values
        assert 0 <= probe <= upper < 1 and repeat[2] < 1
        assert w < 24 or density >= FLOOR
        clt, _ = gaussian(k, w)
        print(f"{log_x:9g} {k:7d} {w:10.4f} {density:9.6f} {density/FLOOR:9.4f} "
              f"{probe:13.6g} {upper:13.6g} {clt:10.6f}")
    print("\nGaussian local-CLT approximation only. Slope is the Gaussian maximum.")
    print("log(X)             k              w        CLT-F    F/floor   slope fraction")
    for log_x in (1e12, 1e16, 1e20):
        k, w = parameters(log_x)
        density, slope = gaussian(k, w)
        print(f"{log_x:9.0e} {k:13d} {w:14.3f} {density:12.8f} {density/FLOOR:10.5f} {slope:16.8g}")


if __name__ == "__main__":
    main()
