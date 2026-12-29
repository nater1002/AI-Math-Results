# Proof of the all-row remainder theorem

Use the notation of the statement. The original square count is multiplicative over coprime factors, so $A=\prod x_p$. Each $d_p>1$ and $1<x_p\le d_p$. The hypothesis implies $x_p\mid A\mid n^2-1$, and $d_p\mid n$. If $\rho_p=0$, then $x_p\mid d_p^2\mid n^2$, whence $x_p\mid 1$, a contradiction. Thus every $\rho_p$ is a positive integer.

Put $F_p=d_p^2-\rho_p=x_p\lfloor d_p^2/x_p\rfloor$. Consequently $AT=\prod F_p$. For each $p$, $F_p\le d_p^2-1$ and $F_q\le d_q^2$ for the other factors. Therefore $AT\le n^2-(n/d_p)^2$. Since there is another prime factor, $(n/d_p)^2\ge4$. The equation $AKB=n^2-1$ gives $AT<AKB$, so $T<KB$, $Y>0$ and $AY=n^2-1-\prod F_p$. The same inequality gives the asserted individual lower bound on $AY$.

When $p\parallel n$, the odd-prime count is $x_p=(p+1)/2$. The exact division identity $p^2=2(p-1)x_p+1$ gives $\lfloor p^2/x_p\rfloor=2(p-1)$. Multiplying the divisibilities for these simple rows proves $\Phi\mid T$.

Finally, $Y+K=KA-T$. Since $G\mid A$ and $G\mid T$, we have $G\mid Y+K$. Reduction modulo every common divisor gives $\gcd(Y,G)=\gcd(K,G)$. Also $\gcd(B,T)$ divides $KB-T=Y$. These results are formalized directly from the original finite-set count, with all hypotheses explicit.

The proof is an elementary necessary condition, not a contradiction for all hypothetical solutions.
