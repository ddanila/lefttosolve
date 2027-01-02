"""Build the four-page research note from the repository root.

Requires Python 3, ReportLab 5.2, pypdf 7.4 and the DejaVu and Lato fonts.
No network access or plotting package is needed.
"""
from pathlib import Path
from html import escape
from hashlib import sha256
import re
import subprocess

from pypdf import PdfReader
from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas
from reportlab.platypus import Paragraph

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "output" / "pdf" / "exact-interpolation.pdf"
SOURCE = "https://github.com/ddanila/lefttosolve/blob/"
REV = "266b3252b84e2a8c080226d04b7556b5f915b6f2"
NOTES = SOURCE + REV + "/problems/mo-449366-c2/"
PROOF = SOURCE + REV + "/proofs/mo-449366-c2.lean"
MO = "https://mathoverflow.net/questions/449366"
SITE = "https://lefttosolve.com/p/mo-449366-c2"
RECEIPT = "https://lefttosolve.com/r/219972"
STATEMENT = ("https://github.com/lefttosolve2/open-math-agents/blob/"
             "6fd7981c20ff6c57c200312da656849f1d420cb3/statements/mo-449366-c2.lean#L20-L48")
TRANSITION = ("https://github.com/leanprover-community/mathlib4/blob/"
              "0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/"
              "SpecialFunctions/SmoothTransition.lean#L144-L234")
STEIN = "https://doi.org/10.2307/1970066"
DIGEST = "2e031caa177fc3ab2dec99efea65c338d32ce26cbee2ebb67988294077ed700d"
W, H = A4
M = 48
C = W - 2*M
INK = "#162F44"
TEXT = "#1F3543"
TEAL = "#00685F"
ORANGE = "#B54825"
SUB = "#485F70"
QUIET = "#C4D4D4"
PALE = "#ECF5F1"
LIGHT = "#F2F5F7"
RUST = "#FDEDE5"
WHITE = "#FFFFFF"


def register(name, pattern, stem):
    path = subprocess.check_output(["fc-match", "-f", "%{file}", pattern], text=True)
    if Path(path).stem != stem:
        raise RuntimeError(f"Expected {stem}.ttf for {pattern}, found {path}")
    pdfmetrics.registerFont(TTFont(name, path))


register("Body", "DejaVu Serif", "DejaVuSerif")
register("BodyBold", "DejaVu Serif:style=Bold", "DejaVuSerif-Bold")
register("Em", "DejaVu Serif:style=Italic", "DejaVuSerif-Italic")
register("Sans", "Lato", "Lato-Regular")
register("Strong", "Lato:style=Heavy", "Lato-Heavy")
register("Thick", "Lato:style=Black", "Lato-Black")
register("Code", "DejaVu Sans Mono", "DejaVuSansMono")
pdfmetrics.registerFontFamily("Body", normal="Body", bold="BodyBold", italic="Em", boldItalic="BodyBold")
pdfmetrics.registerFontFamily("Sans", normal="Sans", bold="Strong", italic="Sans", boldItalic="Strong")
OUT.parent.mkdir(exist_ok=True, parents=True)
pdf = canvas.Canvas(str(OUT), pagesize=A4, pageCompression=1, invariant=True)
pdf.setTitle("Exact interpolation fails for derivative norms")
pdf.setAuthor("Left to Solve research notes, ddanila repository")
pdf.setSubject("A Lean disproof of MO 449366-c2 and extensions to mixed exponents")
page = 0


def color(c):
    return colors.HexColor(c)


def line(x1, top1, x2, top2, c=QUIET, lw=0.65):
    pdf.setLineWidth(lw)
    pdf.setStrokeColor(color(c))
    pdf.line(x1, H-top1, x2, H-top2)


def box(x, top, width, height, c):
    pdf.setFillColor(color(c))
    pdf.rect(x, H-top-height, width, height, fill=1, stroke=0)


def label(x, top, text, font="Sans", size=10, c=TEXT, align="left", url=None):
    width = pdfmetrics.stringWidth(text, font, size)
    if align == "center":
        x -= width/2
    if align == "right":
        x -= width
    assert x >= 0 and x+width < W, text
    pdf.setFont(font, size)
    pdf.setFillColor(color(c))
    pdf.drawString(x, H-top, text)
    if url:
        pdf.linkURL(url, (x, H-top-3, x+width, H-top+size), relative=0, thickness=0)


def link(url, name):
    return f'<link href="{escape(url, quote=True)}" color="{TEAL}"><u>{name}</u></link>'


def text(s, x=M, width=C, size=10.6, lead=15.7, gap=8, font="Body", c=TEXT, center=False):
    global y
    style = ParagraphStyle("block", fontName=font, fontSize=size, leading=lead, textColor=color(c),
                           alignment=TA_CENTER if center else 0, splitLongWords=False,
                           allowWidows=0, allowOrphans=0)
    block = Paragraph(s, style)
    _, height = block.wrap(width, H)
    block.drawOn(pdf, x, H-y-height)
    y += height + gap


def math(s, size=12, lead=20, gap=9):
    text(s, size=size, lead=lead, c=TEAL, center=True, gap=gap)


def heading(title):
    global y
    label(M, y+14, title, "Strong", 15.5, INK)
    y += 22


def note(s, gap=8):
    text(s, size=10.1, lead=13.7, gap=gap, font="Sans", c=SUB)


def start(section, title, subtitle):
    global page, y
    page += 1
    pdf.bookmarkPage(f"p{page}")
    pdf.addOutlineEntry(title, f"p{page}")
    box(M, 29, 18, 3.2, TEAL)
    label(M+25, 34, "ANALYSIS    /    RESEARCH NOTE", "Strong", 8.5, TEAL)
    label(W-M, 34, f"0{page}    /    {section.upper()}", "Strong", 8.5, SUB, "right")
    line(M, 45, W-M, 45)
    size = min(27, C/pdfmetrics.stringWidth(title, "Thick", 1))
    label(M, 80, title, "Thick", size, INK)
    y = 93
    text(subtitle, font="Sans", size=12.4, lead=16, gap=13, c=SUB)


def end(file, title):
    print(f"Page {page}, content ends at {y:.1f} pt")
    assert y <= 783, f"Page {page} overflows at {y}"
    line(M, 792, W-M, 792)
    label(M, 809, "MO 449366-c2   /   2 JANUARY 2027", "Strong", 8.4, SUB, url=SITE)
    label(W/2, 809, title, "Strong", 9.2, TEAL, "center", file)
    label(W-M, 809, f"{page}   /   4", "Strong", 9.2, SUB, "right")
    pdf.showPage()


def polygon():
    global y
    # Plot the unsmoothed template with exact vertices, without interpolation.
    h = 132
    x0 = M + 39
    sx = (C-78)/4
    mid = y+63
    sy = 40
    box(M, y, C, h, LIGHT)
    for k, s in ((0, 1), (2, -1)):
        path = pdf.beginPath()
        path.moveTo(x0+sx*k, H-mid)
        path.lineTo(x0+sx*(k+1), H-mid+s*sy)
        path.lineTo(x0+sx*(k+2), H-mid)
        path.close()
        pdf.setFillColor(color("#CEEAE0" if s == 1 else "#F9DED1"))
        pdf.drawPath(path, fill=1, stroke=0)
    line(x0-17, mid, x0+4*sx+17, mid, "#96AAB1")
    for a, b, d, e, c in ((0, 0, 1, 1, TEAL), (1, 1, 2, 0, TEAL),
                          (2, 0, 3, -1, ORANGE), (3, -1, 4, 0, ORANGE)):
        line(x0+a*sx, mid-b*sy, x0+d*sx, mid-e*sy, c, 2.2)
    for a, b, d, name in ((0, 0, 16, "(0, 0)"), (1, 1, -8, "(1, 1)"),
                          (3, -1, 16, "(3, −1)"), (4, 0, -9, "(4, 0)")):
        pdf.setFillColor(color(INK))
        pdf.circle(x0+a*sx, H-mid+b*sy, 2.55, fill=1, stroke=0)
        label(x0+a*sx, mid-b*sy+d, name, "Strong", 10, INK, "center")
    label(x0+sx, mid-10, "area 1", "Strong", 10, TEAL, "center")
    label(x0+3*sx, mid+17, "area 1", "Strong", 10, ORANGE, "center")
    y += h+5
    note("Figure 1. The polygon before smoothing. Its absolute area is 2, its variation is 4 and its slope jumps have total magnitude 6. The gap 4² &gt; 2 × 6 leaves room to smooth the corners.", 11)


def band(items, gap=12):
    global y
    width = C/len(items)
    box(M, y, C, 51, PALE)
    for i, (head, value) in enumerate(items):
        if i:
            line(M+i*width, y+8, M+i*width, y+43)
        x = M+(i+0.5)*width
        label(x, y+16, head, "Strong", 8.9, TEAL, "center")
        label(x, y+37, value, "Body", 13.3, INK, "center")
    y += 51 + gap


start("The counterexample", "Exact interpolation fails for derivative norms",
      "Two opposite peaks settle the exact Jensen interpolation question in "
      + link(STATEMENT, "Left to Solve MO 449366-c2") + ". The proof is formalized in Lean 4.")
text(link(MO, "Ryan Hendricks") + " asked if a convex logarithm could interpolate derivative "
     "norms and yield the Gagliardo-Nirenberg inequality. On the line, take the three "
     "exponents equal to 1 and derivative orders 0, 1 and 2. The arguments "
     "<i>a</i>(1), <i>a</i>(1) − 1 and <i>a</i>(1) − 2 are equally spaced for every "
     "coordinate rule <i>a</i>. Log-convexity would imply")
math("‖f′‖₁² ≤ ‖f‖₁ ‖f″‖₁.", 15, 23, 12)
polygon()
heading("A smooth witness with exact bounds")
text("Let " + link(TRANSITION, "S") + " be Mathlib’s nondecreasing smooth transition, zero on "
     "x ≤ 0 and one on x ≥ 1. Set R(x) equal to the integral of S from 0 to x. "
     "Stretch the polygon horizontally and vertically by 100 and round each corner with R.")
math("f(x) = R(x) − 2R(x − 100) + 2R(x − 300) − R(x − 400).", 12.2)
text("The affine tails cancel beyond 401. On x ≥ 0, x − 1 ≤ R(x) ≤ x. On successive "
     "intervals cut at 0, 100, 200, 300 and 401, this bounds |f| by x + 6, 206 − x, "
     "x − 194 and 407 − x. The values of f at 100 and 300 are at least 99 and at "
     "most −99 respectively. The four weighted translates of S′ have total absolute "
     "mass at most 6. Since f′ rises from 0 to 1, the last norm is positive.")
band([("ABSOLUTE AREA", "0 < ‖f‖₁ ≤ 23,000"),
      ("VARIATION", "‖f′‖₁ ≥ 396"), ("SLOPE VARIATION", "1 ≤ ‖f″‖₁ ≤ 6")])
math("<b>396² = 156,816 &gt; 138,000 = 23,000 × 6.</b>", 13.3, 21, 8)
text("This disproves exact log-convexity even when a new positive profile can be chosen "
     "for each triple. The usual inequalities allow a multiplicative constant.", gap=6)
note("The " + link(PROOF + "#L379-L435", "signed Lean proof") + " checks smoothness, compact support, "
     "integrability and all three positive norms. " + link(RECEIPT, "Receipt 219972") +
     " identifies the submitted file. The next pages give stronger companion theorems.", 0)
end(PROOF, "Open the Lean disproof")

start("The line", "Exactly one exponent works on the line",
      "Let N<sub>k</sub> be the L<super>p</super> norm of the kth derivative of a nonzero, smooth, compactly supported "
      "real function on the line. The same exponent p is used at every order.")
text("Fix integers 0 &lt; j &lt; m and 1 ≤ p &lt; ∞. The following "
     + link(NOTES+"Orders.lean#L262-L271", "equivalence") +
     " holds for each pair of orders separately.")
math("(N<sub>j</sub>)<super>m</super> ≤ (N₀)<super>m−j</super> (N<sub>m</sub>)<super>j</super> "
     " for every input   ⇔   p = 2.", 14.2, 24)
heading("1    Why 2 works")
text("At p = 2, integration by parts gives a nonnegative quadratic for every real b.")
math("‖bf + f″‖₂² = b² N₀² − 2b N₁² + N₂².")
text("Set b = N₁²/N₀². If the left side vanishes, bf + f″ = 0. The energy "
     "bf² + (f′)² is then constant and vanishes off the support, forcing f = 0. "
     "Hence N₁² &lt; N₀ N₂. Apply this to each derivative to get increasing differences "
     "of log Nₖ. This proves every strict chord inequality. The "
     + link(NOTES+"Tight.lean#L116-L142", "best factor is 1") +
     " because long smoothly tapered cosines approach equality. Taking the supremum "
     "of the affine extensions of the unit segments gives a "
     + link(NOTES+"Envelope.lean", "convex interpolant") + " for the entire log sequence.")
heading("2    A third harmonic detects every other exponent")
text("Use g<sub>t</sub>(x) = cos x + t cos(3x) and let A(t) be the integral of "
     "|g<sub>t</sub>|<super>p</super> over one period. The identity "
     "g<sub>t</sub> = cos x (1 + t (4 cos² x − 3)) fixes the zeros for |t| &lt; 1/4. "
     "One may differentiate in t even for p = 1. Integrating the derivative of "
     "4p sin x cos x |cos x|<super>p</super> gives")
math("(p + 2) A′(0) = p (p − 2) A(0),     A(0) &gt; 0.")
text("A quarter-period shift after each differentiation multiplies the perturbation "
     "coefficient by −3. Write w<sub>k</sub> = (−3)<super>k</super>. The endpoint "
     "product minus the middle power, evaluated on the pth powers of the norms, is")
math("D(t) = A(t)<super>m−j</super> A(w<sub>m</sub>t)<super>j</super> − A(w<sub>j</sub>t)<super>m</super>.")
text("Here D(0) = 0. The sign of D′(0) is the sign of (p − 2) times the bracket "
     "[(m − j) + j w<sub>m</sub> − m w<sub>j</sub>]. It has the sign "
     "of w<sub>m</sub> since j · 3<super>m</super> &gt; m · 3<super>j</super> + (m − j). "
     "Choose small t of sign opposite to D′(0). Then D(t) &lt; 0 for all j. "
     "On n periods with smooth cutoffs of width 1 the moment is n times the periodic "
     "integral plus a fixed boundary term. Strict inequalities persist for large n.")
heading("3    The sharp squared constant at p = 1")
text("A central difference and its integral remainder give 2h N₁ ≤ 2N₀ + h² N₂. "
     "Put h = N₁/N₂ to obtain N₁² ≤ 2N₀ N₂. Conversely, n alternating smoothed tents "
     "of half-width n yield a ratio above 2 − 32/n for n ≥ 16. The endpoint bumps "
     "of successive second derivatives cancel at their joins.", gap=6)
note("See " + link(STEIN, "E. M. Stein (1957)") +
     " and Lean proofs of " + link(NOTES+"Threshold.lean", "the threshold") +
     " and " + link(NOTES+"Row.lean#L178-L234", "the near-extremizers") + ".", 0)
end(NOTES+"EqualExponents.md", "Details of the line classification")

start("The Euclidean plane", "Two waves defeat all intermediate orders",
      "Use the pointwise operator norm of each multilinear derivative.")
text("<b>Theorem.</b> Fix 1 ≤ p &lt; ∞ and m ≥ 2. There is one smooth compact input f "
     "such that every derivative has a finite, positive L<super>p</super> norm Q<sub>k</sub> "
     "and all the following inequalities hold at once.")
math("(Q<sub>j</sub>)<super>m</super> &gt; (Q₀)<super>m−j</super> (Q<sub>m</sub>)<super>j</super>"
     "     for every 0 &lt; j &lt; m.", 13, 22)
text("For p ≠ 2 take a counterexample from the line times a long cutoff in the other "
     "coordinate. After division by the strip length to the power 1/p, each norm "
     "approaches its one-dimensional counterpart. The finite family of strict gaps "
     "survives. Now take p = 2.")
heading("1    Choose two directions")
text("Let K = 4m, B = K<super>m</super> and take small t &gt; 0. On a square of side "
     "2π take")
math("g(x, y) = cos(Kx) + t cos(x + By).", 13.4)
text("With X and Y the coordinate functionals, the kth derivative is "
     "T = a X<super>⊗k</super> + b (X + BY)<super>⊗k</super>, where "
     "a = K<super>k</super> cos(Kx + kπ/2) and b = t cos(x + By + kπ/2). At k ≥ 1 "
     "freeze all but one arguments at the horizontal unit vector. The remaining "
     "linear form has coordinates (a + b, Bb). Hence ‖T‖² ≥ (a + b)² + B²b².")
heading("2    Bound the highest derivative")
text("At k = m put H = (1 + B)<super>m</super> and C = |a + b|. For a tuple of unit "
     "vectors let z be the largest absolute vertical component. The product of horizontal "
     "components has magnitude at most 1 − z²/2. Replacing X by X + BY changes that "
     "product by at most mBz + Hz², by expanding the terms linear in z separately.")
text("If C ≥ 8H|b|, the tensor value has magnitude at most C + mB|b|z − Cz²/4. "
     "Completing the square gives ‖T‖² ≤ (a + b)² + 9(mB)² b². The general estimate "
     "adds at most 36H²t² on the strip |a| ≤ (8H + 1)t. Its relative area tends to "
     "zero, since a cosine has only finitely many zeros per period.")
heading("3    A single level separates the orders")
text("Let W<sub>k</sub> be the integral of the squared norm over the square, A = (2π)²/2. "
     "The waves are orthogonal. For small t the strip costs at most At². We get")
math("W₀ = A(1 + t²),   W<sub>j</sub> ≥ A(K<super>2j</super> + (1 + B²)t²)  for j ≥ 1,<br/>"
     "W<sub>m</sub> ≤ A(K<super>2m</super> + (2 + 9m²B²)t²).", 11.6, 18)
text("Divide by K<super>2k</super>. The two endpoints are at most A(1 + K²t²), and all "
     "intermediate values exceed it since K<super>2j+2</super> ≤ B². This gives every "
     "strict chord. Cut off first in y, then in x. Each limit divides a fixed edge "
     "contribution by the number of periods, preserving the strict inequalities.", gap=6)
note("The " + link(NOTES+"Projection.lean#L43", "operator norm bound") + ", "
     + link(NOTES+"Mass.lean#L53", "integral estimates") + " and "
     + link(NOTES+"AllOrders.lean#L111", "common compact example") + " are checked in Lean.", 0)
end(NOTES+"AllOrders.md", "Details of the two-wave construction")

start("Mixed exponents", "Distinct exponents still give counterexamples",
      "One input rules out exact interpolation even for strict scaling parameters.")
text("Write Q<sub>k</sub>(p) for the L<super>p</super> norm of the pointwise operator norm "
     "of the kth derivative on the plane. Fix x ≥ 1 and m ≥ 2. There are a smooth, compactly "
     "supported f and a δ &gt; 0 such that, for every x &lt; q &lt; r &lt; p &lt; x + δ "
     "and each 0 &lt; j &lt; m, some j/m &lt; θ &lt; 1 satisfies")
math("1/p − j/2 = (1 − θ)/q + θ (1/r − m/2),<br/>"
     "Q<sub>j</sub>(p) &gt; Q₀(q)<super>1−θ</super> Q<sub>m</sub>(r)<super>θ</super>.", 12.6, 21)
heading("1    Keep the strict gap")
text("For a coordinate rule a, the horizontal distances from the middle argument "
     "to the zeroth and highest order arguments are")
math("L = j/2 + a(q) − a(p),     R = (m − j)/2 + a(p) − a(r).")
text("If both are positive, convexity of the logarithm requires")
math("(L + R) log Q<sub>j</sub>(p) ≤ R log Q₀(q) + L log Q<sub>m</sub>(r).", 11.8)
text("At q = p = r = x, page 3 gives the strict reverse inequality for every j. "
     "Each norm varies continuously with its exponent. Indeed, the powers at x/2 and "
     "2x together dominate the variable power near x. The finite family of strict "
     "gaps persists under small changes of all three exponents and both distances.")
text("Both t and 1/t are 1-Lipschitz for t ≥ 1. In reciprocal coordinates the weight "
     "θ = L/(L + R) gives the displayed scaling. Because p exceeds q and r, L &gt; j/2 "
     "and 0 &lt; R &lt; (m − j)/2. Hence θ &gt; j/m. The raw coordinate uses a "
     "different weight and also fails.")
heading("2    Remove the continuity assumption on a")
text("After fixing f, choose any finite list of coordinate rules and include 1/t. "
     "Start with a sufficiently short interval above x. For each rule in turn, partition "
     "the remaining exponents by the integer part of a(t)/δ, taking δ small enough "
     "for the strict gaps. Keep an uncountable cell. At the end every coordinate "
     "difference is small. Any three points ordered q &lt; r &lt; p from this "
     "uncountable set defeat every rule at every intermediate order.")
heading("A numerical illustration")
text("At q = 2.001, r = 2.005, p = 2.01 and orders 0, 1, 2, the product of two "
     "tapered cosines (10,000 periods per axis) gives these ratios to the interpolated norm.", gap=8)
band([("RECIPROCAL COORDINATE", "1.0500734"), ("RAW COORDINATE", "1.0546424")], 8)
note("These " + link(NOTES+"mixed.py", "quadrature results") + " illustrate the phenomenon. "
     "The " + link(NOTES+"OpenRange.lean#L28", "open range") + " and "
     + link(NOTES+"Interior.lean#L22", "uncountable set") +
     " are existence theorems. The " + link(NOTES+"check.py", "replay script") +
     " checks 40 modules with Lean 4.33.1. AI-assisted research note for review.", 0)
end(NOTES+"Mixed.md", "Details of the mixed case")

pdf.save()
if sha256((ROOT/"proofs/mo-449366-c2.lean").read_bytes()).hexdigest() != DIGEST:
    raise ValueError("The submitted proof has changed")
reader = PdfReader(OUT)
assert len(reader.pages) == 4 and len(reader.outline) == 4
targets = set()
for i, pg in enumerate(reader.pages):
    content = pg.extract_text()
    assert len(content) > 1600 and "449366-c2" in content
    assert "�" not in content and "\0" not in content
    for ann in pg.get("/Annots", []):
        obj = ann.get_object()
        uri = obj["/A"]["/URI"]
        assert uri.startswith("https://")
        if uri.startswith(SOURCE):
            file, _, frag = uri.removeprefix(SOURCE + REV + "/").partition("#")
            src = (ROOT / file).read_text()
            if frag:
                assert max(int(t) for t in re.findall("[0-9]+", frag)) <= len(src.splitlines())
        targets.add(uri)
assert {MO, SITE, STATEMENT, RECEIPT, TRANSITION, STEIN, NOTES+"OpenRange.lean#L28"} <= targets
print(f"Verified {len(targets)} distinct destinations in {len(reader.pages)} pages")
print(sha256(OUT.read_bytes()).hexdigest(), OUT.relative_to(ROOT))
