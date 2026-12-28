"""Generate publication-quality 300-DPI figures for Gekhtman Conjecture 4.1.

Produces two visually distinct figures directly from the exact warped-product
metric and Dirichlet Green's operator geodesic BVP solver in ../compute.py:
  1. hero_gekhtman_pursuit.png   -- 3-panel visual thesis (invariant spiral on
     the base torus T^2, exact trapping-strip sign margins, and o(exp(-1/x))
     BVP velocity convergence across N in {16, 40, 100}).
  2. fig_geodesic_pursuit.png    -- 2-panel 3-revolution pursuit orbit dynamics
     (base decay x(Delta y) + boundary-layer phase capture inset, and periodic
     y-projection crossings demonstrating quotient separation >= pi between
     subsequential fiber closed geodesics y* = 0 and y* = pi).
"""

# Standard Library
from math import asin, cos, pi, sin, sqrt
from pathlib import Path
import sys

# Third Party
import matplotlib as mpl
import matplotlib.pyplot as plt
import numpy as np

FIG_DIR = Path(__file__).resolve().parent
DRAFT_DIR = FIG_DIR.parent
sys.path.insert(0, str(DRAFT_DIR))

# First Party
import compute  # noqa: E402

NAVY = '#1B365D'
CRIMSON = '#B83A2D'
TEAL = '#1C7C7D'
AMBER = '#C67D1B'
SLATE = '#4A5568'
LIGHT_GRAY = '#E6E9EF'
SAND = '#F6EFE4'
INK = '#1E2430'


def configure_style() -> None:
    """Configure clean editorial Matplotlib typography and strokes."""
    mpl.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'mathtext.fontset': 'stixsans',
        'axes.edgecolor': '#8B95A5',
        'axes.linewidth': 0.85,
        'axes.labelcolor': INK,
        'axes.titlesize': 10.5,
        'axes.titleweight': 'bold',
        'axes.labelsize': 9.2,
        'xtick.color': SLATE,
        'ytick.color': SLATE,
        'xtick.labelsize': 8.3,
        'ytick.labelsize': 8.3,
        'legend.fontsize': 7.8,
        'legend.frameon': True,
        'legend.facecolor': 'white',
        'legend.edgecolor': '#D5DAE3',
        'grid.color': LIGHT_GRAY,
        'grid.linewidth': 0.7,
        'figure.facecolor': 'white',
        'axes.facecolor': 'white',
    })


def compute_orbit_trace(
    n_agents: int = 16,
    x0: float = 0.06,
    psi0: float = 4.0 * pi / 3.0,
    revolutions: int = 3,
    steps_per_rev: int = 30,
) -> dict[str, np.ndarray]:
    """Use the exact checked reduced trajectory from compute.py."""
    raw: dict[str, list[float]] = {}
    compute.integrate_pursuit_orbit(
        n_agents=n_agents,
        x0=x0,
        psi0=psi0,
        revolutions=revolutions,
        steps_per_rev=steps_per_rev,
        bvp_cells=48,
        bvp_iters=5,
        trace=raw,
    )
    y0 = raw['y0'][0]
    return {
        'y0': np.array(raw['y0']),
        'bl_dy': np.array(raw['bl_dy']),
        'bl_psi': np.array(raw['bl_psi']),
        'rev_y': np.array(raw['rev_y']),
        'rev_dy': np.array(raw['rev_y']) - y0,
        'rev_x': np.array(raw['rev_x']),
        'rev_psi': np.array(raw['rev_psi']),
        'psi_star': np.array(raw['psi_star']),
    }


def make_hero_figure(trace: dict[str, np.ndarray]) -> None:
    """Build the 3-panel hero figure (hero_gekhtman_pursuit.png)."""
    fig, axes = plt.subplots(
        1,
        3,
        figsize=(12.2, 3.55),
        gridspec_kw={'width_ratios': [1.05, 1.05, 1.0], 'wspace': 0.29},
    )

    # --- Panel A: Invariant spiral on base torus T^2 (x, y mod 2pi) ---
    ax = axes[0]
    ax.set_title('A. Invariant Spiral on Base Torus $T^2$', loc='left', pad=8)

    # Draw wrapped invariant strip branches A <= y - 1/x <= B over 0.018..0.064
    x_band = np.linspace(0.019, 0.064, 500)
    inv_x = 1.0 / x_band
    for m in range(2, 9):
        y_lo = (inv_x + compute.STRIP_A - 2.0 * pi * m) / (2.0 * pi)
        y_hi = (inv_x + compute.STRIP_B - 2.0 * pi * m) / (2.0 * pi)
        mask = (y_hi >= -0.02) & (y_lo <= 1.02)
        if np.any(mask):
            ax.fill_between(
                x_band[mask],
                np.clip(y_lo[mask], 0.0, 1.0),
                np.clip(y_hi[mask], 0.0, 1.0),
                color=SAND,
                alpha=0.95,
                edgecolor='#D9C7A8',
                linewidth=0.55,
                zorder=1,
            )

    # Plot actual 3-revolution pursuit orbit wrapped on [0, 1) (break at wrap)
    rev_x = trace['rev_x']
    rev_y_mod = np.mod(trace['rev_y'], 2.0 * pi) / (2.0 * pi)
    seg_x: list[float] = []
    seg_y: list[float] = []
    labeled = False
    for idx in range(len(rev_x)):
        if idx > 0 and rev_y_mod[idx] < rev_y_mod[idx - 1] - 0.5:
            ax.plot(
                seg_x,
                seg_y,
                color=CRIMSON,
                linewidth=1.85,
                zorder=3,
                label='Reduced trajectory ($N=16$)' if not labeled else None,
            )
            labeled = True
            seg_x, seg_y = [], []
        seg_x.append(rev_x[idx])
        seg_y.append(rev_y_mod[idx])
    if seg_x:
        ax.plot(
            seg_x,
            seg_y,
            color=CRIMSON,
            linewidth=1.85,
            zorder=3,
            label='Reduced trajectory ($N=16$)' if not labeled else None,
        )

    # Direction arrows along the first revolution segment
    arrow_idx = 22
    ax.annotate(
        '',
        xy=(rev_x[arrow_idx + 2], rev_y_mod[arrow_idx + 2]),
        xytext=(rev_x[arrow_idx], rev_y_mod[arrow_idx]),
        arrowprops=dict(arrowstyle='->', color=CRIMSON, lw=1.6),
        zorder=4,
    )

    # Closed fiber geodesic circle x = 0 and antipodal limit fibers y*=0, pi
    ax.axvline(0.0, color=TEAL, linewidth=2.6, zorder=4)
    ax.scatter(
        [0.0, 0.0],
        [0.0, 0.50],
        color=[TEAL, NAVY],
        s=46,
        marker='D',
        zorder=5,
        clip_on=False,
    )
    ax.annotate(
        '',
        xy=(0.0045, 0.49),
        xytext=(0.0045, 0.015),
        arrowprops=dict(arrowstyle='<->', color=NAVY, lw=1.2),
        zorder=5,
    )
    ax.text(
        0.0068,
        0.25,
        '$d_M \\geq \\pi$',
        color=NAVY,
        fontsize=8.2,
        fontweight='bold',
        va='center',
        bbox=dict(boxstyle='round,pad=0.18', fc='white', ec='none', alpha=0.85),
        zorder=6,
    )
    ax.text(
        0.005,
        0.96,
        'Limit fibers\n$x=0$',
        color=TEAL,
        fontsize=7.8,
        fontweight='bold',
        va='top',
        bbox=dict(boxstyle='round,pad=0.18', fc='white', ec='none', alpha=0.82),
        zorder=6,
    )

    # Strip label in clean open area
    ax.plot([], [], color='#D9C7A8', linewidth=5.5, alpha=0.8, label='Strip $A \\leq \\psi \\leq B$')
    ax.set_xlim(-0.003, 0.065)
    ax.set_ylim(-0.045, 1.045)
    ax.set_xlabel('Base coordinate $x$')
    ax.set_ylabel('Periodic coordinate $y / (2\\pi)$')
    ax.set_yticks([0.0, 0.25, 0.50, 0.75, 1.0])
    ax.set_yticklabels(['$0$', '$1/4$', '$1/2$', '$3/4$', '$1$'])
    ax.grid(True, linestyle='--', alpha=0.65)
    ax.legend(loc='lower right', framealpha=0.94, borderpad=0.4)

    # --- Panel B: Exact Phase-Strip Sign Margins ---
    ax = axes[1]
    ax.set_title('B. Invariant Strip Sign Margins', loc='left', pad=8)

    u = np.linspace(3.55, 4.82, 400)
    h_vals = 1.0 + 0.8 * (np.sin(u) + np.cos(u))
    cos_vals = np.cos(u)
    psi_star = float(trace['psi_star'][0])

    ax.axvspan(compute.STRIP_A, compute.STRIP_B, color=SAND, alpha=0.95, zorder=1)
    ax.axvline(compute.STRIP_A, color=AMBER, linestyle=':', linewidth=1.2, zorder=2)
    ax.axvline(compute.STRIP_B, color=AMBER, linestyle=':', linewidth=1.2, zorder=2)
    ax.axhline(0.0, color='#7A8599', linewidth=0.85, zorder=2)
    ax.axhline(-0.25, color=TEAL, linestyle=':', linewidth=0.9, alpha=0.6, zorder=2)

    ax.plot(u, h_vals, color=NAVY, linewidth=2.0, label='$H(u) = 1 + \\frac{4}{5}(\\sin u + \\cos u)$', zorder=3)
    ax.plot(u, cos_vals, color=TEAL, linewidth=1.75, linestyle='--', label='$\\cos u$ (leading drift $\\dot{y} \\propto -\\cos u$)', zorder=3)

    h_a = 1.0 - 4.0 * sqrt(2.0) / 5.0
    h_b = 1.0 - 2.0 * sqrt(6.0) / 5.0
    cos_b = -(sqrt(6.0) - sqrt(2.0)) / 4.0
    ax.scatter(
        [compute.STRIP_A, compute.STRIP_B, psi_star],
        [h_a, h_b, 0.0],
        color=[CRIMSON, CRIMSON, NAVY],
        s=[34, 34, 38],
        zorder=5,
    )
    ax.scatter([compute.STRIP_B], [cos_b], color=TEAL, s=30, zorder=5)

    # Inward trapping arrows near y = 0.25 inside strip
    ax.annotate(
        '',
        xy=(compute.STRIP_A + 0.14, 0.23),
        xytext=(compute.STRIP_A - 0.02, 0.23),
        arrowprops=dict(arrowstyle='->', color=CRIMSON, lw=1.6),
        zorder=5,
    )
    ax.annotate(
        '',
        xy=(compute.STRIP_B - 0.14, 0.23),
        xytext=(compute.STRIP_B + 0.02, 0.23),
        arrowprops=dict(arrowstyle='->', color=CRIMSON, lw=1.6),
        zorder=5,
    )
    ax.text(
        compute.STRIP_A + 0.03,
        0.28,
        '$\\dot{\\psi} > 0$',
        color=CRIMSON,
        fontsize=8.6,
        fontweight='bold',
        ha='left',
        va='bottom',
        zorder=5,
    )
    ax.text(
        compute.STRIP_B - 0.03,
        0.28,
        '$\\dot{\\psi} < 0$',
        color=CRIMSON,
        fontsize=8.6,
        fontweight='bold',
        ha='right',
        va='bottom',
        zorder=5,
    )

    ax.annotate(
        '$H(A) \\approx -0.131$',
        xy=(compute.STRIP_A, h_a),
        xytext=(3.57, -0.38),
        fontsize=8.4,
        color=CRIMSON,
        arrowprops=dict(arrowstyle='->', color=CRIMSON, lw=0.8, shrinkA=0, shrinkB=3),
    )
    ax.annotate(
        '$H(B) \\approx +0.020$',
        xy=(compute.STRIP_B, h_b),
        xytext=(3.95, 0.09),
        fontsize=8.4,
        color=CRIMSON,
        arrowprops=dict(arrowstyle='->', color=CRIMSON, lw=0.8, shrinkA=0, shrinkB=3),
    )
    ax.annotate(
        '$\\psi^*$',
        xy=(psi_star, 0.0),
        xytext=(4.24, -0.16),
        fontsize=8.2,
        fontweight='bold',
        color=NAVY,
        arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.8, shrinkA=0, shrinkB=3),
    )
    ax.text(
        4.48,
        -0.33,
        '$\\cos u < -1/4$',
        color=TEAL,
        fontsize=8.4,
        ha='left',
    )

    ax.set_xlim(3.55, 4.82)
    ax.set_ylim(-0.98, 0.42)
    ax.set_xlabel('Phase variable $u = y - 1/x$ (rad)')
    ax.set_ylabel('Value')
    ax.set_xticks([3.6, compute.STRIP_A, 4.2, compute.STRIP_B, 4.7])
    ax.set_xticklabels(['$3.6$', '$A=\\frac{5\\pi}{4}$', '$4.2$', '$B=\\frac{17\\pi}{12}$', '$4.7$'])
    ax.grid(True, linestyle='--', alpha=0.65)
    ax.legend(loc='lower left', framealpha=0.94, borderpad=0.35)

    # --- Panel C: Geodesic BVP Velocity Asymptotic Residual ---
    ax = axes[2]
    ax.set_title('C. Geodesic BVP Velocity Error', loc='left', pad=8)

    x_grid = [0.050, 0.045, 0.040, 0.035, 0.030, 0.025, 0.020]
    styles = [
        (16, NAVY, 'o', '$N=16$ ($h=\\pi/8$)'),
        (40, TEAL, 's', '$N=40$ ($h=\\pi/20$)'),
        (100, CRIMSON, '^', '$N=100$ ($h=\\pi/50$)'),
    ]
    # The same residual as Table 1, in 30-digit decimal arithmetic: in double
    # precision the points near x = 0.02 are roundoff, not the residual.
    for n_val, color, marker, label in styles:
        max_errs = [compute.dec_max_residual(x_val, n_val) for x_val in x_grid]
        ax.semilogy(
            x_grid,
            max_errs,
            color=color,
            marker=marker,
            markersize=4.8,
            linewidth=1.7,
            label=label,
        )

    ax.invert_xaxis()
    ax.set_xlabel('Base coordinate $x$ (decreasing $\\rightarrow$)')
    ax.set_ylabel('$\\max_{\\psi} \\|V + \\frac{h}{2}\\nabla a\\| / (\\frac{h}{2} e^{-1/x})$')
    ax.set_xticks([0.05, 0.04, 0.03, 0.02])
    ax.set_ylim(1e-17, 1e-4)
    ax.grid(True, which='major', linestyle='--', alpha=0.65)
    ax.legend(loc='lower left', framealpha=0.94, borderpad=0.35)

    fig.subplots_adjust(left=0.06, right=0.985, top=0.89, bottom=0.16, wspace=0.30)
    out_path = FIG_DIR / 'hero_gekhtman_pursuit.png'
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f'Wrote {out_path}')


def make_body_figure(trace: dict[str, np.ndarray]) -> None:
    """Build the 2-panel orbit & quotient-separation body figure."""
    fig, axes = plt.subplots(
        1,
        2,
        figsize=(10.8, 4.05),
        gridspec_kw={'width_ratios': [1.05, 1.0], 'wspace': 0.28},
    )

    rev_dy_post = trace['rev_dy'] - trace['rev_dy'][0]
    rev_turns = rev_dy_post / (2.0 * pi)
    rev_x = trace['rev_x']
    psi_star = float(trace['psi_star'][0])

    # --- Panel A: Base decay x(Delta y) + boundary-layer phase capture inset ---
    ax = axes[0]
    ax.set_title('A. Three-Revolution Reduced Trajectory ($N=16$)', loc='left', pad=8)

    # Constant phase psi = psi_cap: x_asym(Delta y) = 1 / (1/x_cap + Delta y).
    # It approximates the trajectory and is not an invariant curve.
    x_asym = 1.0 / (1.0 / rev_x[0] + rev_dy_post)
    ax.plot(
        rev_turns,
        rev_x,
        color=NAVY,
        linewidth=2.3,
        label='Numerical reduced trajectory $x(\\Delta y)$',
        zorder=3,
    )
    ax.plot(
        rev_turns,
        x_asym,
        color=AMBER,
        linewidth=1.4,
        linestyle='--',
        label='Constant-phase approximation $(1/x_{\\mathrm{cap}} + \\Delta y)^{-1}$',
        zorder=4,
    )
    ax.fill_between(rev_turns, 0.0, rev_x, color='#EBF1F8', alpha=0.55, zorder=1)

    ax.annotate(
        f'$x_{{\\mathrm{{cap}}}} = {rev_x[0]:.4f}$',
        xy=(0.0, rev_x[0]),
        xytext=(0.28, 0.062),
        fontsize=8.0,
        color=NAVY,
        arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.8),
    )
    ax.annotate(
        f'$x_{{3\\,\\mathrm{{rev}}}} = {rev_x[-1]:.4f}$',
        xy=(3.0, rev_x[-1]),
        xytext=(2.10, 0.015),
        fontsize=8.0,
        color=NAVY,
        arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.8),
    )
    ax.text(
        0.04,
        0.08,
        'Total loop length $L(\\beta^t) \\geq 2\\pi \\approx 6.2832$\n(strictly non-collapsing)',
        transform=ax.transAxes,
        fontsize=7.7,
        color=SLATE,
        bbox=dict(boxstyle='round,pad=0.3', fc='white', ec='#D5DAE3', alpha=0.95),
    )

    ax.set_xlim(-0.05, 3.08)
    ax.set_ylim(0.0, 0.078)
    ax.set_xlabel('Winding revolutions $\\Delta y / (2\\pi)$')
    ax.set_ylabel('Base coordinate $x$')
    ax.set_xticks([0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0])
    ax.grid(True, linestyle='--', alpha=0.65)
    ax.legend(loc='lower left', bbox_to_anchor=(0.01, 0.24), framealpha=0.95, borderpad=0.35)

    # Clean inset raised cleanly into the open upper-right quadrant
    inset = ax.inset_axes([0.46, 0.59, 0.50, 0.35])
    inset.set_facecolor('white')
    inset.axhspan(compute.STRIP_A, compute.STRIP_B, color=SAND, alpha=0.9, zorder=1)
    inset.axhline(compute.STRIP_A, color=AMBER, linestyle=':', linewidth=0.9)
    inset.axhline(compute.STRIP_B, color=AMBER, linestyle=':', linewidth=0.9)
    inset.axhline(psi_star, color=NAVY, linestyle='--', linewidth=0.95, zorder=2)
    inset.plot(
        trace['bl_dy'] * 1.0e5,
        trace['bl_psi'],
        color=CRIMSON,
        linewidth=1.8,
        zorder=3,
    )
    inset.text(
        9.7,
        psi_star - 0.12,
        '$\\psi^* \\approx 4.414$',
        color=NAVY,
        fontsize=7.1,
        ha='right',
    )
    inset.text(
        0.35,
        compute.STRIP_A + 0.03,
        '$A$',
        color=AMBER,
        fontsize=7.2,
        fontweight='bold',
    )
    inset.text(
        0.35,
        compute.STRIP_B + 0.03,
        '$B$',
        color=AMBER,
        fontsize=7.2,
        fontweight='bold',
    )
    inset.set_title('Phase capture $\\psi = y - 1/x$', fontsize=7.8, fontweight='bold', pad=3)
    inset.set_xlabel('$\\Delta y \\; (\\times 10^{-5})$', fontsize=7.2, labelpad=1)
    inset.set_ylabel('$\\psi$ (rad)', fontsize=7.2, labelpad=1)
    inset.set_xlim(0.0, 10.2)
    inset.set_ylim(3.86, 4.64)
    inset.set_yticks([4.0, 4.2, 4.4, 4.6])
    inset.tick_params(labelsize=6.8)

    # --- Panel B: Periodic y-projection and antipodal limit-fiber separation ---
    ax = axes[1]
    ax.set_title('B. Limit-Fiber Crossings and Quotient Separation', loc='left', pad=8)

    rev_y_mod = np.mod(trace['rev_y'], 2.0 * pi)
    # Break curve cleanly at 2pi -> 0 wraps
    seg_t: list[float] = []
    seg_y: list[float] = []
    labeled = False
    for idx in range(len(rev_turns)):
        if idx > 0 and rev_y_mod[idx] < rev_y_mod[idx - 1] - pi:
            ax.plot(
                seg_t,
                seg_y,
                color=NAVY,
                linewidth=1.8,
                zorder=3,
                label='Orbit projection $y(t)\\;\\mathrm{mod}\\;2\\pi$' if not labeled else None,
            )
            labeled = True
            seg_t, seg_y = [], []
        seg_t.append(rev_turns[idx])
        seg_y.append(rev_y_mod[idx])
    if seg_t:
        ax.plot(
            seg_t,
            seg_y,
            color=NAVY,
            linewidth=1.8,
            zorder=3,
            label='Orbit projection $y(t) \\bmod 2\\pi$' if not labeled else None,
        )

    ax.axhline(0.0, color=TEAL, linestyle='--', linewidth=1.3, zorder=2, label='Fiber limit $y^* = 0$')
    ax.axhline(pi, color=CRIMSON, linestyle='--', linewidth=1.3, zorder=2, label='Fiber limit $y^* = \\pi$')

    # Locate exact crossing points along rev_y for y = 2pi m and y = 2pi m + pi
    # using the same post-capture origin y_min = y_cap as rev_turns.
    y_min = float(trace['rev_y'][0])
    y_max = float(trace['rev_y'][-1])
    m_start = int(np.floor(y_min / (2.0 * pi))) - 1
    m_end = int(np.ceil(y_max / (2.0 * pi))) + 1
    cross_0 = []
    cross_pi = []
    for m in range(m_start, m_end + 1):
        y_target_0 = 2.0 * pi * m
        if y_min <= y_target_0 <= y_max:
            cross_0.append((y_target_0 - y_min) / (2.0 * pi))
        y_target_pi = 2.0 * pi * m + pi
        if y_min <= y_target_pi <= y_max:
            cross_pi.append((y_target_pi - y_min) / (2.0 * pi))

    ax.scatter(cross_0, [0.0] * len(cross_0), color=TEAL, s=48, marker='D', zorder=5, clip_on=False)
    ax.scatter(cross_pi, [pi] * len(cross_pi), color=CRIMSON, s=48, marker='o', zorder=5)

    # Place double-headed separation arrow and callout strictly in the open gap [2.22, 2.64]
    x_bar = 2.60
    ax.annotate(
        '',
        xy=(x_bar, pi - 0.08),
        xytext=(x_bar, 0.08),
        arrowprops=dict(arrowstyle='<->', color=CRIMSON, lw=1.6),
        zorder=5,
    )
    # The callout sits low in the band so its box clears the third rising
    # orbit branch, which passes x = 1.68 + y / (2 pi) at height y.
    ax.text(
        x_bar - 0.05,
        0.29 * pi,
        '$\\inf_c\\,\\sup_s\\; d_M \\geq \\pi$\n(1-Lipschitz\n$y$-projection)',
        color=CRIMSON,
        fontsize=7.6,
        ha='right',
        va='center',
        bbox=dict(boxstyle='round,pad=0.22', fc='white', ec='#E8C4BF', alpha=0.96),
        zorder=6,
    )

    ax.set_xlim(-0.05, 3.08)
    ax.set_ylim(-0.32, 2.38 * pi)
    ax.set_xlabel('Winding revolutions $\\Delta y / (2\\pi)$')
    ax.set_ylabel('Quotient angle $y\\;\\mathrm{mod}\\;2\\pi$ (rad)')
    ax.set_xticks([0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0])
    ax.set_yticks([0.0, 0.5 * pi, pi, 1.5 * pi, 2.0 * pi])
    ax.set_yticklabels(['$0$', '$\\pi/2$', '$\\pi$', '$3\\pi/2$', '$2\\pi$'])
    ax.grid(True, linestyle='--', alpha=0.65)
    ax.legend(
        loc='upper center',
        ncol=3,
        fontsize=7.0,
        framealpha=0.96,
        borderpad=0.30,
        handlelength=1.4,
        columnspacing=0.75,
    )

    fig.subplots_adjust(left=0.07, right=0.985, top=0.89, bottom=0.15, wspace=0.28)
    out_path = FIG_DIR / 'fig_geodesic_pursuit.png'
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f'Wrote {out_path}')


def main() -> None:
    configure_style()
    trace = compute_orbit_trace()
    make_hero_figure(trace)
    make_body_figure(trace)


if __name__ == '__main__':
    main()
