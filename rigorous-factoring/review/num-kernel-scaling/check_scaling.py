"""Numerical checks of frozen supplement §12. Run with python3 -I (see RESULT.md)."""
import math
import os
import resource
from fractions import Fraction

# Apply the job limits before importing numerical libraries.
os.sched_setaffinity(0, {78, 79})
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
            "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[var] = "1"
cap = 4 * 1024**3
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
resource.setrlimit(resource.RLIMIT_AS, (min(n for n in (soft, hard, cap) if n >= 0), hard))

import numpy as np
from scipy.integrate import quad, trapezoid
from scipy.special import roots_legendre

SIGMA = 3 / 5
CENTER, WIDTH = 1.5, 3 / 8
LEFT, RIGHT = CENTER - WIDTH, CENTER + WIDTH


def bump(z):
    z = np.asarray(z)
    out = np.zeros_like(z, dtype=float)
    inside = np.abs(z) < 1
    u = z[inside] ** 2
    out[inside] = np.exp(-u / (1 - u))
    return out


def psi(v):
    return bump((v - CENTER) / WIDTH)


def v_integral(a):
    val, _ = quad(lambda v: psi(v)**2 * math.exp(2*a*SIGMA*v),
                  LEFT, RIGHT, epsabs=2e-14, epsrel=2e-14)
    return 2 * np.pi * val  # a I(a), including its limit at zero


def fourier(q, nodes, masses):
    """Direct complex quadrature on batches of frequencies, positive phase."""
    parts = []
    for start in range(0, len(q), 128):
        phase = q[start:start+128, None] * nodes
        parts.append(np.exp(1j * phase) @ masses)
    return np.concatenate(parts)


class FrequencyGrid:
    def __init__(self, cutoff, dq, n):
        self.q = np.arange(round(cutoff/dq) + 1) * dq
        self.z = (np.arange(n) + 0.5) * (2/n) - 1
        self.v = CENTER + WIDTH * self.z
        self.bump_mass = bump(self.z) * (2/n)
        self.rho_mass = self.bump_mass / np.sum(self.bump_mass)

    def kernel(self, a, q):
        return fourier(q, self.v, WIDTH*self.bump_mass*np.exp(a*SIGMA*self.v))

    def rho_hat(self, q):
        return fourier(q, self.z, self.rho_mass)

    def kernel_norm(self, a):
        return (2/a) * trapezoid(abs(self.kernel(a, self.q))**2, x=self.q)

    def toy_norm(self, delta, long, b):
        # Split |K_d-K_L|^2 into two squares and a cross term. Resolve each
        # on its own frequency scale. The cross term decays on q=L*t.
        q = self.q
        kd = self.kernel(delta, q)
        kl = self.kernel(long, q)
        kd_low = self.kernel(delta, q * delta/long)
        f2_high = abs(self.rho_hat(q * b/delta))**2
        f2_low = abs(self.rho_hat(q * b/long))**2
        short_energy = trapezoid(f2_high * abs(kd)**2, x=q) / delta
        long_energy = trapezoid(f2_low * abs(kl)**2, x=q) / long
        cross = trapezoid(f2_low * (kd_low * kl.conj()).real, x=q) / long
        return (short_energy + long_energy - 2*cross) / np.pi


def physical_norm(X, n):
    """Integrate the smoothed toy measure on the cell, in u=log x."""
    delta, long, H = X**-0.5 / 64, X**-0.25, 2*X
    b = delta/8
    z, w = roots_legendre(n)
    rho_mass = w * bump(z)
    rho_mass /= np.sum(rho_mass)
    # h=H exp(b z), dW=h^sigma rho(z) dz
    input_mass = H**SIGMA * np.exp(SIGMA*b*z) * rho_mass
    cell_energy = 0.
    tilted_energy = 0.
    support = []
    for a in (delta, long):
        # r=log(H/x)/a. The integrand vanishes outside [lower,upper].
        lower, upper = LEFT - b/a, RIGHT + b/a
        r = (upper+lower)/2 + z * ((upper-lower)/2)
        x = H * np.exp(-a*r)
        density = (psi(r[:, None] + (b/a)*z) @ input_mass) / (a*x)
        du_weights = (a*(upper-lower)/2)*w
        cell_energy += du_weights @ density**2
        tilted_energy += du_weights @ (x**(1-SIGMA) * density)**2
        support.append((H*math.exp(-a*upper), H*math.exp(-a*lower)))
    assert X < support[1][0] < support[1][1] < support[0][0] < support[0][1] < 3*X
    return cell_energy, tilted_energy


def fit(x, y):
    slope, intercept = np.polyfit(np.log(x), np.log(y), 1)
    return slope, math.exp(intercept)


def main():
    coarse = FrequencyGrid(384, 0.5, 512)
    fine = FrequencyGrid(768, 0.25, 1024)
    widths = 10.0**(-np.arange(1, 7))
    norms = []
    print("a       direct I(a)     Parseval I(a)   a*I(a)          rel.diff    rel.refinement")
    for a in widths:
        measured = fine.kernel_norm(a)
        reference = v_integral(a) / a
        refinement = abs(coarse.kernel_norm(a) / measured - 1)
        error = abs(measured / reference - 1)
        assert error < 1e-10 and refinement < 1e-8
        norms.append(measured)
        print(f"{a:.0e} {measured:16.10f} {reference:16.10f} {a*measured:15.11f} {error:11.3g} {refinement:14.3g}")
    for k in (6, 3):
        print(f"fit last {k}: exponent %.10f  constant %.10f" % fit(widths[-k:], norms[-k:]))
    print(f"limiting constant 2*pi*int psi^2 = {v_integral(0):.12f}")

    print("X      cell energy      tilted spatial    spectral /(2pi)    ratio to X^(-4/5)*I(delta)/(2pi)   relative errors (Plancherel, spatial refinement, spectral refinement)")
    Xs = 10.0**np.arange(3, 8)
    energies = []
    narrow_norms = []
    for X in Xs:
        delta, long = X**-0.5 / 64, X**-0.25
        energy, tilted = physical_norm(X, 192)
        coarse_energy, _ = physical_norm(X, 96)
        spectral = fine.toy_norm(delta, long, delta/8)
        rough_spectral = coarse.toy_norm(delta, long, delta/8)
        narrow_norms.append(fine.kernel_norm(delta))
        scale = X**(2*(SIGMA-1)) * narrow_norms[-1] / (2*np.pi)
        errors = abs(tilted/spectral-1), abs(coarse_energy/energy-1), abs(rough_spectral/spectral-1)
        assert max(errors) < 2e-8 and 0 < energy/scale < 1
        energies.append(energy)
        print(f"{X:.0e} {energy:16.11f} {tilted:16.9f} {spectral:16.9f} {energy/scale:15.10f} " +
              " ".join(f"{e:.3g}" for e in errors))
    for k in (5, 3):
        print(f"toy fit last {k}: exponent %.10f  constant %.10f" % fit(Xs[-k:], energies[-k:]))
    print("I(delta) fit all 5: exponent %.10f  constant %.10f" % fit(Xs, narrow_norms))
    print(f"I(delta) limiting coefficient = {64*v_integral(0):.10f}")
    sigma = Fraction(3, 5)
    shift, f_squared, kernel = 2*(sigma-1), 2*Fraction(1, 50), Fraction(1, 2)
    assert shift + f_squared + kernel == Fraction(-13, 50)
    print(f"toy power {shift}+{kernel} = {shift+kernel}")
    print(f"vertical bound power {shift}+{f_squared}+{kernel} = {shift+f_squared+kernel}")


if __name__ == "__main__":
    main()
