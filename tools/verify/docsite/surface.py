"""A numerical illustration of MathFinLib.lognormalTerminalPDF at fixed S₀, r and σ.

The perspective mesh is generated once, in the same Lean-free build as the HTML.
The figure links to the strike derivative identity, not a claim about rounded values.
"""

from math import exp, log, pi, sqrt


def density(k: float, t: float) -> float:
    vol = 0.25 * sqrt(t)
    d2 = (log(100 / k) + (0.03 - 0.25**2 / 2) * t) / vol
    return exp(-d2**2 / 2) / (sqrt(2 * pi) * k * vol)


def surface() -> str:
    def point(i: int, j: int, floor: bool = False) -> str:
        u, v = i / 96, j / 36
        z = 0 if floor else density(40 + 144 * u, 0.16 + 1.84 * v)
        return f"{28 + 376*u + 181*v:.1f},{234 - 67*u + 119*v - 4550*z:.1f}"

    def row(j: int) -> str:
        return " ".join(point(i, j) for i in range(97))

    # Paint from back to front. Each intervening strip covers the grid behind it.
    grid = " ".join(f"M{point(i, 0, True)} L{point(i, 36, True)}" for i in range(0, 97, 8))
    grid += " ".join(f"M{point(0, j, True)} L{point(96, j, True)}" for j in range(0, 37, 4))
    mesh = []
    for j in range(37):
        lines = " ".join(f"M{point(i,j-1)} L{point(i,j)}" for i in range(0, 97, 2)) if j else ""
        mesh.append(f'<path d="M{row(j)} V370 H{28+181*j/36:.1f} Z" fill="url(#wash)" stroke="none"/>'
                    f'<path d="M{row(j)}" stroke="url(#wire)" stroke-width="{1.5 if j % 6 == 0 else 0.9}"/>'
                    f'<path d="{lines}" stroke="url(#wire)" stroke-opacity=".68" stroke-width=".72"/>')
    return f"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 624 394" fill="none">
<title>Black–Scholes terminal price density</title>
<desc>At spot 100, volatility 25% and rate 3%, the density spreads as maturity T
increases from 0.16 to 2 years. The horizontal price coordinate K runs from 40 to 184.</desc>
<defs>
<linearGradient id="wash" x1="0" y1="0" x2="0.35" y2="1">
<stop stop-color="#73d5bb"/><stop offset=".55" stop-color="#afe9dd"/><stop offset="1" stop-color="#e1f7ef"/>
</linearGradient>
<linearGradient id="wire" gradientUnits="userSpaceOnUse" x2="580" y2="200">
<stop stop-color="#0b645e"/><stop offset=".45" stop-color="#00816f"/><stop offset="1" stop-color="#157791"/>
</linearGradient>
<clipPath id="outline"><path d="M{row(0)} L{' '.join(point(96,j) for j in range(1,37))}
L{' '.join(point(i,36) for i in reversed(range(96)))} L{' '.join(point(0,j) for j in reversed(range(36)))} Z"/></clipPath></defs>
<style>text{{font-family:Georgia,serif;font-style:italic;font-size:21px;fill:#194c50}}
.axis{{stroke:#528581}}.label{{stroke:#518782}}@media(prefers-color-scheme:dark){{text{{fill:#ddf7ef}}.axis,.label{{stroke:#90b6ae}}}}</style>
<g class="axis" stroke-width=".85">
<path d="{grid}" stroke-opacity=".42" stroke-dasharray="3 4"/>
<path d="M28 234 209 353 605 282m-9-3 9 3-7 6 M209 353 228 365m-3-8 3 8-9 1M28 234V59l-5 8m5-8 5 8"/>
</g>
<g clip-path="url(#outline)" stroke-linejoin="round">{''.join(mesh)}</g>
<path d="M{row(36)}" stroke="#006357" stroke-width="2"/>
<path d="M{point(40,0)}V206" class="label" stroke-dasharray="3 5"/>
<path d="M{point(40,0)} H314 L337 62h24" class="label"/>
<circle cx="184.7" cy="{point(40,0).split(',')[1]}" r="4" fill="#006357" stroke="white" stroke-width="1.5"/>
<g><text x="13" y="41">f</text><text x="78" y="313">T</text><text x="599" y="309">K</text>
<text x="374" y="70">f(K, T) = e<tspan dy="-10" font-size="14">rT</tspan><tspan dy="10"> ∂²C / ∂K²</tspan></text></g>
<g style="font-size:15px"><text x="196" y="374" style="font:inherit">40</text><text x="366" y="345" style="font:inherit">100</text>
<text x="521" y="317" style="font:inherit">160</text></g></svg>"""
