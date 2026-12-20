"use strict";

function natural(x, name, minimum=0n){
 const z=typeof x==="bigint"?x:Number.isSafeInteger(x)?BigInt(x):-1n;
 if(z<minimum)throw new RangeError(name+" must be an exact integer >= "+minimum);
 return z;
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function min(a,b){return a<b?a:b;}

function twoPairModel(moduli,budgets,options){
 if(!Array.isArray(moduli)||!Array.isArray(budgets)||moduli.length!==4||budgets.length!==4)throw new TypeError("need four ordered moduli and four budgets");
 if(!options||typeof options!=="object"||Array.isArray(options))throw new TypeError("options must be an object");
 const d=moduli.map(x=>natural(x,"modulus",1n)), asked=budgets.map(x=>natural(x,"budget"));
 if(new Set(d).size!==4)throw new RangeError("equal moduli must be merged");
 const g=d.reduce(gcd), a=d.map(x=>x/g);
 for(let i=0;i<2;i++)for(let j=2;j<4;j++)if(gcd(a[i],a[j])!==1n)throw new RangeError("normalized cross-pair moduli must be coprime");
 const h=gcd(a[0],a[1]), k=gcd(a[2],a[3]), hs=[h,k], caps=[a[0]/h,a[1]/h,a[2]/k,a[3]/k];
 const mode=options.mode??"atMost",distinct=options.distinct??true;
 if(!["atMost","exact"].includes(mode)||typeof distinct!=="boolean")throw new RangeError("invalid mode or distinct flag");
 if(mode==="exact"&&distinct&&asked.some((u,i)=>u>d[i]))throw new RangeError("infeasible exact distinct quota");
 const effective=asked.map((u,i)=>min(u,d[i])), u=effective.map((x,i)=>x/caps[i]), r=effective.map((x,i)=>x%caps[i]);
 const F=[u[0]+u[1],u[2]+u[3]], weight=[caps[0]*caps[1],caps[2]*caps[3]];
 const M=g*h*k*weight[0]*weight[1], period=natural(options.period??M,"period",1n);
 if(period%M)throw new RangeError("period must be a multiple of the least period");
 return {d,asked,mode,distinct,g,hs,caps,u,r,F,weight,effective,M,period};
}

// Minimum dot product of two opposite-packed vectors on n identical bins.
function oppositeIntersection(n,h,k,p,q){
 if(!n)return 0n;
 const u=p/h,r=p%h,v=q/k,s=q%k,t=u+v;
 return t+1n<n?0n:t+1n===n?r*s:(t-n)*h*k+r*k+s*h;
}

// At most one nonendpoint bin per family. An exceptional marked bin has
// length pinned by the residue of the remaining demand modulo width.
function markedExtremes(cap,width,n,total){
 const out=[];
 for(let mask=0;mask<(1<<cap.length);mask++){
   const x=cap.map((c,i)=>mask>>i&1?c:0n);
   const left=total-x.reduce((a,b)=>a+b,0n);
   if(left<0n)continue;
   if(left<=n*width)out.push({x,anonymous:left});
   const t=left%width;
   if(t&&left-t<=n*width){
     for(let j=0;j<cap.length;j++)if(!(mask>>j&1)&&t<cap[j]){
       const z=x.slice();z[j]=t;out.push({x:z,anonymous:left-t});
     }
   }
 }
 return out;
}
function forPatterns(active,g,visit){
 const labels=Array(4).fill(-1);
 function next(i,n){
   if(i===active.length){visit(labels.slice(),n);return;}
   for(let a=0;a<=n;a++)if(a<n||BigInt(n)<g){
     labels[active[i]]=a;next(i+1,Math.max(a+1,n));
   }
   labels[active[i]]=-1;
 }
 next(0,0);
}
function preparePartial(m,labels,L,kind){
 const {hs,caps,r}=m;
 const shares=[0,1].map(p=>labels[2*p]>=0&&labels[2*p]===labels[2*p+1]);
 const reserved=[Array(L).fill(0n),Array(L).fill(0n)], gain=[Array(L).fill(0n),Array(L).fill(0n)], partial=Array(4).fill(null);
 for(let p=0;p<2;p++){
   const i=2*p,j=i+1,same=shares[p]&&!(kind>>p&1);
   for(const a of [i,j])if(labels[a]>=0){
     const z=labels[a], cell=a===j&&shares[p]&&!same?1n:0n;
     partial[a]={outer:BigInt(z),inner:cell,count:r[a]};
     reserved[p][z]=reserved[p][z]>cell+1n?reserved[p][z]:cell+1n;
     gain[p][z]+=r[a]*caps[a===i?j:i];
   }
   if(same)gain[p][labels[i]]-=r[i]*r[j];
   if(reserved[p].some(x=>x>hs[p]))return null;
 }
 return {reserved,gain,partial};
}

function maxTwoPairCoverage(moduli,budgets,options={}){
 const m=twoPairModel(moduli,budgets,options),{g,hs,u,r,F,weight,M}=m,[h,k]=hs;
 const whole1=F[0]/h,whole2=F[1]/k;
 if(whole1+whole2>=g){
   // Side 1's cyclic runs cover the first min(whole1,g) whole outers.
   // Side 2 starts just after them and completes the remaining outers.
   const compact=[];
   for(let p=0;p<2;p++){
     const width=hs[p],L=g*width,base=p===0?0n:(min(whole1,g)*width)%L;
     for(let i=2*p;i<2*p+2;i++){
       const start=(base+(i%2?u[i-1]:0n))%L;
       compact.push({start,count:u[i],partial:r[i]?(start+u[i])%L:null});
     }
   }
   return {...m,complete:true,coveredInLeastPeriod:M,covered:m.period,uncoveredInLeastPeriod:0n,
     plan:{kind:"cyclic-full",axes:compact}, examined:{patterns:0,pairs:0}};
 }
 const active=r.flatMap((x,i)=>x?[i]:[]);let best=null,plan=null,patterns=0,pairs=0;
 forPatterns(active,g,(labels,L)=>{
   const n=g-BigInt(L),both=[0,1].map(i=>labels[2*i]>=0&&labels[2*i]===labels[2*i+1]);
   const kinds=[0,...(both[0]?[1]:[]),...(both[1]?[2]:[]),...(both[0]&&both[1]?[3]:[])];
   for(const kind of kinds){
     const d=preparePartial(m,labels,L,kind);if(!d)continue;
     const X=markedExtremes(d.reserved[0].map(x=>h-x),h,n,F[0]);
     const Y=markedExtremes(d.reserved[1].map(x=>k-x),k,n,F[1]);
     patterns++;
     for(const x of X)for(const y of Y){
       const p=x.anonymous,q=y.anonymous;
       let loss=weight[0]*weight[1]*(n*h*k-k*p-h*q+oppositeIntersection(n,h,k,p,q));
       for(let j=0;j<L;j++){
         loss+=(weight[0]*(h-x.x[j])-d.gain[0][j])*(weight[1]*(k-y.x[j])-d.gain[1][j]);
       }
       pairs++;
       if(best===null||loss<best){
         best=loss;plan={kind:"marked-partials",markedOuterCount:L,partial:d.partial,reserved:d.reserved,
           fullInMarked:[x.x,y.x], anonymousDemand:[p,q]};
       }
     }
   }
 });
 if(best===null||best<=0n||!plan)throw Error("non-saturated optimization invariant");
 const coveredInLeastPeriod=M-best;
 return {...m,complete:false,coveredInLeastPeriod,covered:coveredInLeastPeriod*(m.period/M),
   uncoveredInLeastPeriod:best,plan,examined:{patterns,pairs}};
}

// Bounded explicit witness. Expands only occupied blocks, never scans a whole period.
function expandTwoPairWitness(result,maxOutput=100000n){
 if(!result||typeof result!=="object")throw new TypeError("a compact solution is required");
 const options={mode:result.mode,distinct:result.distinct,period:result.period};
 const input=twoPairModel(result.d,result.asked,options);
 const want=(input.mode==="exact"?input.asked:input.effective).reduce((x,y)=>x+y,0n);
 if(want>natural(maxOutput,"maxOutput",1n)||want>=4294967296n)throw new RangeError("expanded phases exceed guard");
 // Recompute a bounded compact optimum instead of trusting caller-modified runs.
 const {d,g,hs,caps,u,r,F,effective,asked,mode,plan}=maxTwoPairCoverage(input.d,input.asked,options);
 const out=[];
 function emit(i,outer,inner,count){
   const width=hs[Math.floor(i/2)];
   for(let j=0n;j<count;j++)out.push([d[i],outer+g*inner+g*width*j]);
 }
 if(plan.kind==="cyclic-full"){
   for(let i=0;i<4;i++){
     const width=hs[Math.floor(i/2)], L=g*width, x=plan.axes[i];
     for(let k=0n;k<x.count;k++){const flat=(x.start+k)%L;emit(i,flat/width,flat%width,caps[i]);}
     if(r[i])emit(i,x.partial/width,x.partial%width,r[i]);
   }
 }else{
   const t=plan.markedOuterCount;
   for(let p=0;p<2;p++){
     const w=hs[p],a=2*p;
     let consumed=0n;
     function full(outer,inner){
       const i=consumed<u[a]?a:a+1;emit(i,outer,inner,caps[i]);consumed++;
     }
     for(let j=0;j<t;j++){
       const begin=plan.reserved[p][j],end=begin+plan.fullInMarked[p][j];
       for(let k=begin;k<end;k++)full(BigInt(j),k);
     }
     let left=plan.anonymousDemand[p],j=0n;
     while(left){
       const outer=p?g-1n-j:BigInt(t)+j, count=min(w,left);
       for(let k=0n;k<count;k++)full(outer,k);
       left-=count;j++;
     }
     if(consumed!==F[p])throw Error("full block witness count");
   }
   for(let i=0;i<4;i++)if(r[i]){const q=plan.partial[i];emit(i,q.outer,q.inner,q.count);}
 }
 if(mode==="exact")for(let i=0;i<4;i++)for(let z=effective[i];z<asked[i];z++)out.push([d[i],0n]);
 return out;
}

module.exports={maxTwoPairCoverage,expandTwoPairWitness};
