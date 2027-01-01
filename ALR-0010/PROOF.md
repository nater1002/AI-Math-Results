# Proof and scope

Write A=A(n)>1. The divisibility implies (n−1)(n+1)=A(A−1)K. Use a divisor-of-a-product factorization twice: split A across the two columns and cancel the positive factor A; then split A−1 across the remaining columns and cancel A−1. This constructs the six shares and exact quotient, including the 2-adic shared factors. No coprimality of the columns is required.

From the five product equalities, expansion yields hj=K−4, ja=vb+2c, jd=uc+2b, and Ua²=KA−2+2n, with U=ju. In the quadratic algebra represented by x+yα, the trace and norm are 2x+(K−2)y and x²+(K−2)xy+y².

For λ=(b+uc)+bα, the constant coefficient of its square is (uc)(uc+2b)=(uc)jd=U(A−1), and the coefficient of α is (ub)(vb+2c)=(ub)ja=UA. Thus λ²=Uξ. Substitution into the norm and trace gives the listed identities. The characteristic polynomial of any element with integral coefficients is monic with its trace and norm as integer coefficients, giving integrality. For each real root t and K>2, the equation t²+1=(K−2)t gives t>0. The nonnegative natural shares and b>0 give λ(t)>0.

The Lean source derives this certificate from the original finite-set count, with no prime-count restriction, using Mathlib's quadratic algebra. It does not prove the arithmetic ideal-class consequence or exclude the remaining unrestricted composites.

See [formal proof](proofs/Ordowski224OrientedSignedCertificate.lean).
