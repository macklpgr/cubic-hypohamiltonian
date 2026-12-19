#!/usr/bin/env python3
"""Graphs for the smoke tests, deterministic edge numbering."""


def gp(n, k):
    for i in range(n):
        yield (i, (i+1)%n)
        yield (i, n+i)
        yield (n+i, n+(i+k)%n)


def coxeter():
    for i in range(7):
        for k in (1, 2, 3):
            yield (i, 7*k+i)
            yield (7*k+i, 7*k+(i+k)%7)


def tutte_coxeter():
    # LCF [-13,-9,7,-7,9,13]^5.
    for i in range(30):
        yield (i, (i+1)%30)
        j = (i+(-13,-9,7,-7,9,13)[i%6])%30
        if i < j:
            yield (i, j)


if __name__ == "__main__":
    for name, edges in (("petersen", gp(5, 2)), ("gp11", gp(11, 2)),
                        ("coxeter", coxeter()), ("tutte", tutte_coxeter())):
        with open(name+".edges", "w") as f:
            for x, y in edges:
                print(x, y, file=f)
