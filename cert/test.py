"""Positive and adversarial tests for the standalone Python verifier."""
from pathlib import Path
from io import StringIO
from verify import verify


def rejected(graph, proof, girth, labels):
    try:
        verify(StringIO(graph), StringIO(proof), girth, labels)
    except ValueError:
        return
    raise RuntimeError("a deliberately broken certificate was accepted")


def run():
    for name, girth in [("petersen",5),("gp11",5),("coxeter",7),("thomassen",4)]:
        graph = Path(name+".edges").read_text()
        proof = Path(name+".cert").read_text()
        n, _, result = verify(StringIO(graph), StringIO(proof), girth)
        print(name, n, result)
        rejected(graph, proof[:-5], girth, None)
        rejected(graph, proof + " 0", girth, None)
        rejected(graph, "\n".join(proof.splitlines()[:n]+["0"]), girth, None)
        rejected(graph, proof, girth+1, None)

    for n in (124,180):
        stem = "../search/q"+str(n)
        graph = Path(stem+".edges").read_text()
        proof = Path(stem+".cycles").read_text()
        labels = list(map(int, Path(stem+".labels").read_text().split()))
        result = verify(StringIO(graph), StringIO(proof), 8, labels)
        print(n, result)
        rejected(graph, proof, 9, labels)
        rejected(graph, proof + " 0", 8, labels)
        rejected(graph, proof, 8, labels[1:]+labels[:1])
        rejected(graph, proof, 8, labels[:-1])
        edges = graph.splitlines()
        rejected("\n".join([edges[1]] + edges[1:]), proof, 8, labels)
        rejected("\n".join(["0 0"] + edges[1:]), proof, 8, labels)
        cycles = proof.splitlines()
        rejected(graph, "\n".join(cycles[1:]+cycles[:1]), 8, labels)
        row = cycles[0].split()
        row[0],row[2] = row[2],row[0]
        rejected(graph, "\n".join([" ".join(row)]+cycles[1:]), 8, labels)
    print("All expected rejections passed.")


if __name__ == "__main__":
    run()
