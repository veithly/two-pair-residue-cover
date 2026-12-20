'use strict';

const test=require('node:test');
const assert=require('node:assert/strict');
const {maxTwoPairCoverage,expandTwoPairWitness}=require('../index.js');
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}

function check(ok,msg){assert.ok(ok,msg);}
function pop(v){v-=((v>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);return Math.imul((v+(v>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
function masks(m,L){
 const n=1<<m,lanes=Math.ceil(L/32), basis=Array.from({length:lanes},()=>new Uint32Array(m));
 for(let x=0;x<L;x++)basis[x>>>5][x%m]|=1<<(x&31);
 const rows=Array.from({length:lanes},()=>new Uint32Array(n)), w=new Uint8Array(n);
 for(let j=1;j<n;j++){
   const b=j&-j,k=j^b,r=31-Math.clz32(b);w[j]=w[k]+1;
   for(let p=0;p<lanes;p++)rows[p][j]=rows[p][k]|basis[p][r];
 }
 return {n,w,rows,lanes};
}
function index(q,dim){let x=0;for(let i=0;i<4;i++)x=x*dim[i]+q[i];return x;}
function literalOracle(d,L){
 const [A,B,C,D]=d.map(m=>masks(m,L)), dim=d.map(m=>m+1),best=new Uint32Array(dim.reduce((x,y)=>x*y,1));
 for(let i=0;i<A.n;i++)for(let j=0;j<B.n;j++)for(let k=0;k<C.n;k++){
   const base=((A.w[i]*dim[1]+B.w[j])*dim[2]+C.w[k])*dim[3];
   for(let l=0;l<D.n;l++){
     let value=0;for(let p=0;p<A.lanes;p++)value+=pop(A.rows[p][i]|B.rows[p][j]|C.rows[p][k]|D.rows[p][l]);
     const z=base+D.w[l];if(value>best[z])best[z]=value;
   }
 }
 return {best,dim,tuples:A.n*B.n*C.n*D.n};
}
function actualCoverage(L,phases){
 const pp=phases.map(([d,r])=>[Number(d),Number(r)]);
 let n=0;for(let x=0;x<L;x++)if(pp.some(([d,r])=>x%d===r))n++;return n;
}
function witness(s,L){
 const p=expandTwoPairWitness(s), q=[0n,0n,0n,0n], seen=new Set();
 for(const [d,r] of p){
   const i=s.d.indexOf(d), key=d+":"+r;
   check(i>=0&&r>=0n&&r<d,"bad literal phase");
   if(s.distinct)check(!seen.has(key),"repeated phase");
   seen.add(key);q[i]++;
 }
 check(q.every((x,i)=>x===(s.mode==="exact"?s.asked[i]:s.effective[i])),"literal budget count");
 check(BigInt(actualCoverage(L,p))===s.coveredInLeastPeriod,"literal witness volume");
}
function enumeratedVectors(cap,n,limit){
 const vec=[],x=[];
 function gen(j,sum){
   if(j===n){vec.push({x:x.slice(),sum});return;}
   for(let i=0;i<=cap&&sum+i<=limit;i++){x.push(i);gen(j+1,sum+i);x.pop();}
 }
 gen(0,0);return vec;
}
function sideOracle(g,h,A,B,maxA,maxB){
 const U=enumeratedVectors(A,g*h,maxA),V=enumeratedVectors(B,g*h,maxB),out=[];
 for(const u of U)for(const v of V){
   const residual=Array(g).fill(0);
   for(let j=0;j<g;j++)for(let r=0;r<h;r++){const q=j*h+r;residual[j]+=(A-u.x[q])*(B-v.x[q]);}
   out.push({residual,k:[u.sum,v.sum]});
 }
 return out;
}
function unrestrictedOracle(g,h,k,A,B,C,D,q){
 const X=sideOracle(g,h,A,B,q[0],q[1]),Y=sideOracle(g,k,C,D,q[2],q[3]);
 const dim=q.map(k=>k+1),best=new Uint32Array(dim.reduce((x,y)=>x*y,1)),L=g*h*k*A*B*C*D;
 for(const u of X)for(const v of Y){
   let loss=0;for(let j=0;j<g;j++)loss+=u.residual[j]*v.residual[j];
   const z=((u.k[0]*dim[1]+u.k[1])*dim[2]+v.k[0])*dim[3]+v.k[1],s=L-loss;
   if(s>best[z])best[z]=s;
 }
 return {dim,best,L,tuples:X.length*Y.length};
}
function queryAt(i,dim){
 const out=[];for(let j=3;j>=0;j--){out[j]=i%dim[j];i=Math.floor(i/dim[j]);}
 return out;
}

test('nontrivial overlap and a constructive witness',()=>{
 const p=maxTwoPairCoverage([2,4,3,9],[1,1,1,1]);
 assert.equal(p.covered,31n);assert.equal(p.M,36n);assert.equal(p.complete,false);witness(p,36);
});
test('two partials may need to share an inner block',()=>{
 const x=maxTwoPairCoverage([4,6,5,25],[3,2,1,1]);
 assert.equal(x.covered,281n);witness(x,300);
 assert.equal(x.plan.partial[0].outer,x.plan.partial[1].outer);
 assert.equal(x.plan.partial[0].inner,x.plan.partial[1].inner);
});
test('constructive cyclic full cover',()=>{
 const d=[4,8,6,18];
 const x=maxTwoPairCoverage(d,[2,0,3,0]);assert.equal(x.plan.kind,'cyclic-full');
 assert.equal(x.covered,72n);witness(x,72);
 const y=maxTwoPairCoverage(d,[4,8,6,18]);assert.equal(y.covered,72n);witness(y,72);
});
test('exact quotas, repetitions, and period multiple',()=>{
 const d=[2,4,3,9],q=[4,1,3,11];
 assert.throws(()=>maxTwoPairCoverage(d,q,{mode:'exact'}),RangeError);
 const a=maxTwoPairCoverage(d,q,{mode:'exact',distinct:false,period:108n});assert.equal(a.covered,108n);witness(a,36);
 const x=maxTwoPairCoverage(d,[1,1,1,1],{mode:'exact',period:108n});assert.equal(x.covered,93n);witness(x,36);
});
test('independent literal subset brute force across four families',()=>{
 for(const d of [[2,4,3,9],[2,4,3,15],[4,8,6,2],[2,3,5,7]]){
   const L=Number(d.map(BigInt).reduce((a,b)=>a*b/gcd(a,b),1n)),o=literalOracle(d,L);
   for(let i=0;i<o.best.length;i++){
     const q=queryAt(i,o.dim),x=maxTwoPairCoverage(d,q);
     assert.equal(x.covered,BigInt(o.best[i]));if(i%7===0)witness(x,L);
   }
 }
});
test('unrestricted occupancies across multiple gcd classes',()=>{
 for(const [g,h,k,A,B,C,D,q] of [
   [2,2,3,1,2,1,3,[3,3,3,3]],
   [3,2,3,1,2,1,3,[2,2,2,3]],
   [4,1,1,2,3,5,7,[1,1,1,1]],
 ]){
   const d=[g*h*A,g*h*B,g*k*C,g*k*D],o=unrestrictedOracle(g,h,k,A,B,C,D,q);
   for(let n=0;n<o.best.length;n++){
     const x=maxTwoPairCoverage(d,queryAt(n,o.dim));assert.equal(x.covered,BigInt(o.best[n]));
     if(n%9===0)witness(x,o.L);
   }
 }
});
test('large BigInt inputs and bounded explicit expansion',()=>{
 const g=1n<<100n,h=3n**32n,k=5n**25n,A=2n**64n,B=7n**31n,C=11n**22n,D=13n**17n;
 const d=[g*h*A,g*h*B,g*k*C,g*k*D],x=maxTwoPairCoverage(d,[1n,1n,1n,1n]);
 assert.equal(x.covered,d.reduce((s,a)=>s+x.M/a,0n));assert.equal(expandTwoPairWitness(x,4n).length,4);
 const z=maxTwoPairCoverage(d,[d[0],0n,0n,0n]);assert.equal(z.covered,z.M);
 assert.throws(()=>expandTwoPairWitness(z,1000n),RangeError);
});
test('unsupported inputs and untrusted compact metadata',()=>{
 assert.throws(()=>maxTwoPairCoverage([2,4,6,9],[1,1,1,1]),RangeError);
 assert.throws(()=>maxTwoPairCoverage([2,4,3,3],[1,1,1,1]),RangeError);
 assert.throws(()=>maxTwoPairCoverage([2,4,3,9],[1,1,1,1],{period:40n}),RangeError);
 assert.throws(()=>maxTwoPairCoverage([2,4,3,9],[1,-1,1,1]),RangeError);
 const r=maxTwoPairCoverage([2,4,3,9],[1,1,1,1]);
 const c=expandTwoPairWitness({...r,plan:{kind:'cyclic-full',axes:[{count:1n<<1000n}]}});
 assert.equal(c.length,4);assert.equal(actualCoverage(36,c),31);
});
