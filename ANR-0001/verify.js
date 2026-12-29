"use strict";
// Reproducible finite controls; all input primes are explicitly supplied or
// obtained from the two small, explicitly supplied 3-by-3 grids.
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
const lcm=(a,b)=>a/gcd(a,b)*b;
const prod=a=>a.reduce((s,t)=>s*t,1n);
const check=(b,msg)=>{if(!b)throw Error(msg);};
const prime=p=>{if(p<2n)return false;for(let k=2n;k*k<=p;k++)if(p%k===0n)return false;return true;};
const data=rows=>{
 const ps=rows.map(([p])=>BigInt(p));
 check(ps.every(prime)&&new Set(ps).size===ps.length,"distinct prime bases");
 const ds=rows.map(([p,e])=>BigInt(p)**BigInt(e));
 // Direct finite-set definition on each small prime power; independent of formula.
 const xs=ds.map(d=>{let s=new Set();for(let t=0n;t<d;t++)s.add(t*t%d);return BigInt(s.size);});
 const N=prod(ds), A=prod(xs), B=A-1n, M=A*B, Z=N*N-1n;
 return {N,A,B,M,Z,ds,xs,paidA:gcd(Z,A),paidB:gcd(Z,B),paidM:gcd(Z,M)};
};
const sqfree=ps=>data(ps.map(p=>[p,1]));
const out=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const grids=[[[7,283],[2,12,3],[3,1,8]],[[29,107],[3,1,10],[7,22,3]]];
const groups=grids.map(([m,u,v])=>perms.map(pi=>sqfree([...m,...u.map((x,i)=>2*x*v[pi[i]]-1)])));
for(const [i,g] of groups.entries()){
 check(g.every(x=>x.A===g[0].A)&&new Set(g.map(x=>x.N)).size===6,"same true count, six distinct inputs");
 check(g.every(x=>x.paidM!==x.M),"no conjecture counterexample");
 const ar=g.map(x=>({N:x.N,A:x.A,paidA:x.paidA,paidB:x.paidB}));
 console.log(out({grid:i+1,rows:ar}));
}
const g1=groups[0],g2=groups[1];
const seedB=g1.find(x=>x.N===23556071n), seedA=g2.find(x=>x.N===322764751n);
check(seedB.A===981504n&&seedB.paidB===seedB.B&&g1.filter(x=>x!==seedB).every(x=>x.paidB===1n),"B-full permutation transfer fails");
check(seedA.A===11226600n&&seedA.paidA===seedA.A&&g2.filter(x=>x!==seedA).every(x=>x.paidA!==x.A),"A-full permutation transfer fails");
const deletion=[7,11,23,47,283].map(p=>({removed:p,...sqfree([7,11,23,47,283].filter(q=>q!==p))}));
check(deletion.some(x=>x.paidB!==x.B),"B full need not be inherited after deletion");
console.log(out({deletion:deletion.map(x=>({removed:x.removed,N:x.N,A:x.A,B:x.B,paidB:x.paidB}))}));
const cases=[{x:seedB,qs:[743,1321]},{x:data([[3,3],[5,1],[17,1]]),qs:[37]}];
for(const {x,qs} of cases){
 check(x.paidB===x.B,"B full");
 let spec=[1n];
 for(let i=0;i<x.ds.length;i++){const y=spec;spec=[...y.map(z=>z*x.ds[i]),...y.map(z=>z*(2n*x.xs[i]-x.ds[i]))];}
 const kernels=qs.map(q=>{let p=BigInt(q);check(prime(p)&&x.B%p===0n,"output layer");return {q,indices:spec.flatMap((l,i)=>(l*l-1n)%p===0n?[i]:[])};});
 if(x.N===23556071n)check(kernels.every(k=>k.indices.length===2&&k.indices[0]===0&&k.indices[1]===31),"only two trivial channels");
 else check(kernels[0].indices.length===1&&kernels[0].indices[0]===0,"only row-sum channel");
 console.log(out({N:x.N,A:x.A,B:x.B,kernels}));
}
const six=[[13,19,23,29,43,83],[13,19,23,41,1319],[13,23,43,59,419],[13,23,43,71,349],[13,29,31,139,197],[29,43,47,59,97]].map(sqfree);
check(six.every(x=>x.A===11642400n&&gcd(x.N,x.M)===1n&&x.paidM!==x.M),"same count and coprime, no full solution");
const payments=six.map(x=>x.paidM), joint=payments.reduce(lcm,1n);
check(joint===six[0].M,"all layers covered collectively");
console.log(out({A:six[0].A,M:joint,rows:six.map(x=>({N:x.N,paidM:x.paidM}))}));
console.log("PASS: finite negative controls; no counterexample to the conjecture.");

// Independent inverse enumeration for a single fixed count, all n>1.
// For odd p, local count >= p^e/3; for p=2 it is >= 2^e/8.
// Thus every possible nonlinear local row is in the finite loops below.
// The p^1 case is determined by x=(p+1)/2. CRT gives multiplicativity.
function inverseFibre(A){
 const divs=[];for(let t=2n;t*t<=A;t++)if(A%t===0n){divs.push(t);if(t*t!==A)divs.push(A/t);}
 divs.push(A);divs.sort((a,b)=>a<b?-1:a>b?1:0);
 const rows=new Map();
 const add=(p,e,d,x)=>{if(x<2n||A%x!==0n)return;const l=rows.get(x)||[];l.push({p,e,d});rows.set(x,l);};
 for(const x of divs){const p=2n*x-1n;if(prime(p))add(p,1,p,x);}
 // For e >= 2, prime <= sqrt(3A). No unknown integer factorization.
 for(let p=3n;p*p<=3n*A;p+=2n)if(prime(p)){
  for(let e=2,d=p*p;d<=3n*A;e++,d*=p){
   const x=(p*d+(e%2===0?p+2n:2n*p+1n))/(2n*(p+1n));
   add(p,e,d,x);
  }
 }
 for(let e=1,d=2n;d<=8n*A;e++,d*=2n){
  let x=1n;for(let t=d;t>=2n;t/=4n)x+=t<=4n?1n:t/8n;
  add(2n,e,d,x);
 }
 let found=[];
 function rec(rem,pmin,N){
  if(rem===1n){found.push(N);return;}
  for(const x of divs){if(x>rem)break;if(rem%x!==0n)continue;
   for(const row of rows.get(x)||[])if(row.p>pmin)rec(rem/x,row.p,N*row.d);
  }
 }
 rec(A,1n,1n);
 check(new Set(found).size===found.length,"no repeated inverse input");
 return found;
}
const center=sqfree([47,73,109,137,277]), q=66917777n;
check(center.N===14192129071n&&center.A===468424440n&&center.paidA===center.A&&center.paidB===7n&&center.B===7n*q&&prime(q),"inverse seed");
const inv=inverseFibre(center.A), other=inv.filter(n=>n!==center.N), z=center.N**2n%q;
const S=new Set(other.map(n=>n*n%q));
check(inv.length===2075&&other.length===2074&&inv.filter(n=>n%2n===1n).length===686,"complete parity census");
check(S.size===other.length&&!S.has(0n)&&!S.has(1n)&&!S.has(z)&&[...S].every(x=>!S.has(x*z%q)),"no singleton or ordered pair mismatch");
check(center.Z%q===40513091n&&center.paidM!==center.M,"seed is not a counterexample");
console.log(out({N:center.N,A:center.A,B:center.B,preimages:inv.length,other:other.length,orderedPairs:other.length*(other.length-1),unpaid:q,unpaidRemainder:center.Z%q}));
console.log("PASS: complete fixed-count inverse census for the stated seed.");
