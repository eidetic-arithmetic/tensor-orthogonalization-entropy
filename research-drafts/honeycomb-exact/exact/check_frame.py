"""Verify the upper bound directly, including the determinant, over the integers."""
from pathlib import Path
from fractions import Fraction


def check():
    rows = [list(map(int,l.split())) for l in Path(__file__).with_name("frame.txt").read_text().splitlines()]
    if len(rows)!=16 or any(len(r)!=17 for r in rows):
        raise ValueError("wrong frame dimensions")
    if sorted(r[0] for r in rows)!=[36]*7+[54]*6+[108]*2+[324]:
        raise ValueError("wrong spectrum")
    B = [[1]]
    for _ in range(4):
        B = [[(2 if i%2==j%2 else 1)*B[i//2][j//2]
              for j in range(2*len(B))] for i in range(2*len(B))]
    for i,(n,*x) in enumerate(rows):
        for j,(_, *y) in enumerate(rows):
            if sum(x[a]*y[b]*B[a][b] for a in range(16) for b in range(16))!=n*(i==j):
                raise ValueError("bad Gram matrix")
    M = [list(map(Fraction,r[1:])) for r in rows]
    det = 1
    for j in range(16):
        k = next(i for i in range(j,16) if M[i][j])
        if j!=k:
            M[j],M[k] = M[k],M[j]
            det = -det
        det *= M[j][j]
        for i in range(j+1,16):
            t = M[i][j]/M[j][j]
            M[i] = [a-t*b for a,b in zip(M[i],M[j])]
    if abs(det)!=2**13*3**5:
        raise ValueError("wrong determinant")
    print("PASS frame, 256 Gram entries, signed determinant",det)


if __name__=="__main__":
    check()
