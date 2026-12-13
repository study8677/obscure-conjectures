const pBits=96n, Q=1n<<pBits;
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

const skip=38n, unit=1n<<skip; // exact approximant t*2^-58
for(let n=3;n<=235;n+=2){
 const C=algebraicCos(2*n), f=k=>C[((k%(4*n))+4*n)%(4*n)];
 console.log(n);
 for(let j=0;j<n;j++){
  const xy=[f(4*j),f(n-4*j)].map(([l,h])=>{
    const m=fl(l+h,2n*unit);
    if(l<m*unit-2n*unit||h>m*unit+2n*unit)throw Error("coordinate bound insufficient");
    return m.toString();
  });
  console.log(xy.join(' '));
 }
}
