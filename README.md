# Exact gap bounds for the twenty-two-term proof

## Original statement

The specified gap at one half has value $17/3$ for period twenty-nine, and for period thirty-three the gap is at most eight throughout $[9/25,16/25]$.

## Source or original work

Hei Chun Leung and Chi Hoi Yip, Avoiding short progressions in Euclidean Ramsey theory II, first arXiv edition.

## Definitions and assumptions

Dimensions, lengths, coefficients and range restrictions are quantified explicitly in the proposition.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Avoiding short progressions in Euclidean Ramsey theory II

https://arxiv.org/pdf/2611.12360v1

File SHA-256: e132d466194de66f21b5642b1f19cb9f973e17471f07397ac90f4e40caab0e90

Section 3.2, equations 17 and 19, page 7

For the coloring $(p,s)=(29,6)$, the exact calculation gives $G_{29,22}\left(\frac{1}{2}\right)=\frac{17}{3}.$ By the Lipschitz estimate and periodicity in Lemma 2.3, every $U$ satisfying $U\in\left[\frac{1}{2}-\frac{1}{330},\frac{1}{2}+\frac{1}{330}\right]\pmod{29/2}$ satisfies $G_{29,22}(U)\leq 6$. With $[A,B]=[6,17/2]$ in Lemma 2.6, the sufficient condition ( 14 ) becomes $\frac{5a}{2}+\frac{b}{165}\geq\frac{29}{2}.$ In particular, this applies whenever $a\geq 6$.
Next we use $(p,s)=(33,8)$. The exact interval verification in Section 4 establishes $G_{33,22}(U)\leq 8\qquad\left(\frac{9}{25}\leq U\leq\frac{16}{25}\right).$ Taking $[A,B]=[8,17/2]$ in ( 14 ), we obtain $\frac{a}{2}+\frac{7b}{25}\geq\frac{33}{2},\qquad\text{equivalently}\qquad 25a+14b\geq 825.$ Combining ( 18 ) and ( 20 ), we are left with $1\leq a\leq 5,\qquad 25a+14b<825,\qquad b\geq 1,\qquad\gcd(a,b)=1.$ There are $187$ such pairs.
