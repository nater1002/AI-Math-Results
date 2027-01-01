# Proof outline / 证明概要

By CRT, write $X=A(P),Y=A(Q)$, so the three actual counts are $CX,CY,CXY$. If a prime power $D$ divides both $Z_P,Z_Q$, then $M^2N^2\equiv1\pmod D$. Each of $CX(CX-1)$ and $CY(CY-1)$ is divisible by $D$; its consecutive factors are coprime, so the whole prime power belongs to one factor. If either count is divisible by $D$, the mother equality gives $N^2\equiv1\pmod D$ and hence $M^2\equiv1\pmod D$. Otherwise both counts are 1 modulo $D$, hence $C A(N)\equiv1\pmod D$. Multiplying the original equality by $C^2$ and using this congruence gives $C^2N^2\equiv C^2+K(1-C)\pmod D$. Combining with $M^2N^2\equiv1$ yields $D\mid R$. Prime-power factorization gives the lcm conclusion. The mother identity also gives $\gcd(M,C)=1$; if $R=0$, then $M\mid C^2$, contradicting $M>1$. The endpoint applies the verified CRT formula to the actual three blocks, not to free count variables.

中文：对两个删块共同支付的每个完整素数幂，按两个真实计数及其前驱分配。原等式迫使该素数幂整除两个固定障碍之一，再取最小公倍数。非零性由母体的互素性推出。
