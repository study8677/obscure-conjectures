const pBits=64n, Q=1n<<pBits;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const ce=(a,b)=>-fl(-a,b);
const add=([a,b],[c,d])=>[a+c,b+d];
const neg=([a,b])=>[-b,-a];
const sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>{let v=[a*c,a*d,b*c,b*d].sort((x,y)=>x<y?-1:x>y?1:0);return [fl(v[0],Q),ce(v[3],Q)]};
const intvl=x=>[BigInt(x)*Q,BigInt(x)*Q];
function above(T,n){let a=1n,b=T;
 if(b<=0n)return false;
 for(let j=2;j<n;j++){let c=T*b-(a<<(2n*pBits));if(c<=0n)return false;[a,b]=[b,c]}
 return true;
}
function algebraicCos(n){
 let l=0n,h=2n*Q;
 if(above(l,n)||!above(h,n))throw Error('bad start');
 while(h-l>1n){let t=(l+h)>>1n;if(above(t,n))h=t;else l=t}
 const C=[intvl(1)],B=[2n*Q,l];
 for(let k=2;k<=n;k++)B.push(fl(l*B[k-1],Q)-B[k-2]);
 for(let b of B)if(b< -3n*Q||b>3n*Q)throw Error('increase precision');
 for(let k=1;k<=n;k++){let j=BigInt(k),e=2n*j*j-j;C.push([fl(B[k]-e,2n),ce(B[k]+e,2n)])}
 return C.concat(C.slice(1,n).reverse());
}

function iSqrt(n){
 if(n<0n)throw new Error('sqrt below zero');
 if(n<=1n)return n;
 let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y;}
}
function sq([a,b]){
 const lo=a<=0n&&0n<=b?0n:(a*a<b*b?a*a:b*b);
 return [fl(lo,Q),ce(a*a>b*b?a*a:b*b,Q)];
}
function sqrtUp([a,b]){
 if(b<0n)throw new Error('sqrt bound below zero');
 const t=b*Q,s=iSqrt(t);
 return s*s===t?s:s+1n;
}
const dot=(u,v)=>add(mul(u[0],v[0]),mul(u[1],v[1]));
const vsub=(u,v)=>[sub(u[0],v[0]),sub(u[1],v[1])];
const half=([a,b])=>[fl(a,2n),ce(b,2n)];
function certify(n,a,b,c,d){
 if(n<3||n%2!==1|| new Set([a,b,c,d]).size!==4 || [a,b,c,d].some(i=>i<0||i>=n)) throw new Error('Invalid ordered witness');
 const C=algebraicCos(2*n),cos=k=>C[((k%(4*n))+4*n)%(4*n)];
 const V=Array.from({length:n},(_,j)=>[cos(4*j),cos(n-4*j)]);
 function circle(i,j){
  const [x,y]=V[i],[u,v]=V[j];
  return {center:[half(add(x,u)),half(add(y,v))],rad2:half(sub(intvl(1),cos(4*(j-i))))};
 }
 const sm=circle(a,b),lg=circle(c,d);
 const W=vsub(sm.center,lg.center),J=[neg(W[1]),W[0]],N=add(sq(W[0]),sq(W[1]));
 const H=half(sub(sub(lg.rad2,N),sm.rad2));
 const nr=mul(N,sm.rad2);
 const disc=sub(mul(intvl(4),mul(sm.rad2,lg.rad2)),sq(sub(sub(N,sm.rad2),lg.rad2)));
 if(disc[0]<=0n)throw new Error('Could not certify two intersections');
 if(H[0]<=0n)throw new Error('Crescent is not confined to a forward cap');
 const x=[H[0],sqrtUp(nr)],height=sqrtUp(sub(nr,sq(H))),y=[-height,height];
 function pow({center,rad2}){
  const t=vsub(sm.center,center);
  return sub(add(sq(add(x,dot(W,t))),sq(add(y,dot(J,t)))),mul(N,rad2));
 }
 if(pow({center:[intvl(0),intvl(0)],rad2:intvl(1)})[0]<=0n)throw new Error('Box not strictly outside unit disk');
 let min=null,nearest,inside=0,outside=0,fail=[];
 function parent(i,j,p,q){return (i===p&&j===q)||(j===p&&i===q);}
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  if(parent(i,j,a,b)||parent(i,j,c,d))continue;
  const [lo,hi]=pow(circle(i,j));
  if(lo<=0n&&hi>=0n){fail.push([i,j]);continue;}
  const m=lo>0n?lo:-hi;
  if(lo>0n)outside++;else inside++;
  if(min===null||m<min){min=m;nearest=[i,j];}
 }
 return {n,small:[a,b],large:[c,d],inside,outside,failed:fail,nearest,
  scale:Q.toString(),margin:min?.toString(),discriminantLower:disc[0].toString()};
}
const args=process.argv.slice(2);
const fixtures=args.length?[args.map(Number)]:[[235,0,2,97,219]];
for(const row of fixtures){
 const check=certify(...row);
 console.log(JSON.stringify(check));
 if(check.failed.length)process.exitCode=1;
}
