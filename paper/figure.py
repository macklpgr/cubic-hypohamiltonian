"""Produce the four-pole wiring diagram. Only ReportLab is required."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor, white
from pathlib import Path
from wiring import ports

c = Canvas(
    str(Path(__file__).with_name("wiring.pdf")), pagesize=(490, 158), invariant=1
)
ink = HexColor("#101010")
charcoal = HexColor("#242424")
grey = HexColor("#494949")
c.setLineCap(1)


def line(x, y, u, v, col, w=1.5):
    c.setStrokeColor(col)
    c.setLineWidth(w)
    c.line(x, y, u, v)


def node(x, y, r=4):
    c.setFillColor(ink)
    c.circle(x, y, r, fill=1, stroke=0)


def txt(x, y, s, col=ink, size=10, b=False):
    c.setFillColor(col)
    c.setFont("Helvetica-Bold" if b else "Helvetica", size)
    c.drawCentredString(x, y, s)


def label(x, y, s, j, col):
    txt(x - 1.5, y - 3, s, col, 11, True)
    txt(x + 4.8, y - 5, str(j), col, 7, True)


def port(x, y, j, col):
    c.setLineWidth(1.3)
    c.setStrokeColor(col)
    c.setFillColor(col if j >= 2 else white)
    c.circle(x, y, 6.15, fill=1, stroke=1)
    txt(x, y - 2.85, str(j), white if j >= 2 else col, 8.4, True)


for h, X in enumerate([120, 370]):
    line(X, 45, X, 110, ink)
    for r, y in enumerate([110, 45]):
        node(X, y)
        txt(X + 19, y + (8 if not r else -15), "row " + str(r), ink, 8)
        for j, dx in enumerate([-1, 1]):
            x = X + dx * 57
            line(X, y, x, y, ink)
            Y = y + (25 if not r else -25)
            line(x, y, x, Y, charcoal)
            d, b = ports(h, r, j)
            port(x, Y, b, charcoal)
            label(x + dx * 17, Y, "B", j, charcoal)
            c.setDash(3, 2)
            line(x, y, x + dx * 31, y, grey, 1.1)
            c.setDash()
            port(x + dx * 31, y, d, grey)
            label(x + dx * 47, y, "D", h, grey)
            node(x, y)
    txt(X, 145, "HALF  " + str(h), ink, 9.3, True)
c.save()
