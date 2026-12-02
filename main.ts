import{readFileSync as R,mkdirSync as M,writeFileSync as W}from"node:fs";
const I=process.argv[2]||"/input",O=process.argv[3]||"/output";
const L=(a,b)=>{const n=a.length,k=b.length,z=[0];for(let i=0;i<n;i++)z.push(z[i]+(a[i]==0));
const Q=new Array((n+1)*(k+1)).fill(0),S=new Array((n+1)*(k+1)).fill(0);Q[0]=1;S[n*(k+1)+k]=1;
const p=(i,j)=>i?a[i-1]!=1&&Q[(i-1)*(k+1)+j]:!j,t=(i,j)=>i<n?a[i]!=1&&S[(i+1)*(k+1)+j]:j==k;
for(let i=1;i<=n;i++)for(let j=0;j<=k;j++)Q[i*(k+1)+j]=(a[i-1]!=1&&Q[(i-1)*(k+1)+j])||(j>0&&i>=b[j-1]&&!(z[i]-z[i-b[j-1]])&&p(i-b[j-1],j-1))?1:0;
for(let i=n-1;i>=0;i--)for(let j=0;j<=k;j++)S[i*(k+1)+j]=(a[i]!=1&&S[(i+1)*(k+1)+j])||(j<k&&i+b[j]<=n&&!(z[i+b[j]]-z[i])&&t(i+b[j],j+1))?1:0;
if(!Q[n*(k+1)+k])return null;
const d=new Array(n+1).fill(0),f=new Array(n);
for(let j=0;j<k;j++)for(let s=0;s+b[j]<=n;s++)if(p(s,j)&&!(z[s+b[j]]-z[s])&&t(s+b[j],j+1)){d[s]++;d[s+b[j]]--}
let c=0;for(let i=0;i<n;i++){c+=d[i];let e=0;for(let j=0;j<=k;j++)if(Q[i*(k+1)+j]&&S[(i+1)*(k+1)+j]){e=1;break}if(a[i]==0)c=0;if(a[i]==1)e=0;if(c&&!e)f[i]=1;else if(e&&!c)f[i]=0;else if(!c&&!e)return null;else f[i]=-1}
return f};
const Z=(a,b,w)=>{const n=a.length,k=b.length,z=[0];for(let i=0;i<n;i++)z.push(z[i]+(a[i]==0));
const P=Array.from({length:n+1},()=>new Array(k+1).fill(0)),S=Array.from({length:n+1},()=>new Array(k+1).fill(0));
P[0][0]=1;S[n][k]=1;
for(let i=1;i<=n;i++)for(let j=0;j<=k;j++){let v=0;
if(a[i-1]!=1)v+=(1-w[i-1])*P[i-1][j];
if(j>0&&i>=b[j-1]&&!(z[i]-z[i-b[j-1]])){let q=1;for(let t=i-b[j-1];t<i;t++)q*=w[t];
v+=q*(i-b[j-1]==0?P[0][j-1]:a[i-b[j-1]-1]!=1?(1-w[i-b[j-1]-1])*P[i-b[j-1]-1][j-1]:0)}
P[i][j]=v}
for(let i=n-1;i>=0;i--)for(let j=0;j<=k;j++){let v=0;
if(a[i]!=1)v+=(1-w[i])*S[i+1][j];
if(j<k&&i+b[j]<=n&&!(z[i+b[j]]-z[i])){let q=1;for(let t=i;t<i+b[j];t++)q*=w[t];
if(i+b[j]==n)v+=q*(j+1==k?1:0);else if(a[i+b[j]]!=1)v+=q*(1-w[i+b[j]])*S[i+b[j]+1][j+1]}
S[i][j]=v}
const T=P[n][k];if(!T)return null;
const d=new Array(n+1).fill(0);
for(let j=0;j<k;j++)for(let s=0;s+b[j]<=n;s++){if(z[s+b[j]]-z[s])continue;
const p=s==0?j==0?1:0:a[s-1]!=1?(1-w[s-1])*P[s-1][j]:0;if(!p)continue;
const e=s+b[j];let q=1;for(let t=s;t<e;t++)q*=w[t];
const f=e==n?j+1==k?1:0:a[e]!=1?(1-w[e])*S[e+1][j+1]:0;if(!f)continue;
const v=p*q*f;d[s]+=v;d[e]-=v}
const o=new Array(n);let c=0;
for(let i=0;i<n;i++){c+=d[i];o[i]=a[i]==1?1:a[i]==0?0:Math.min(.9999,Math.max(1e-4,c/T))}
return o};
const G=(g,w,h,R,C,sr,sc)=>{let qr=sr?sr.slice():[...Array(h).keys()],qc=sc?sc.slice():[...Array(w).keys()],ir=new Uint8Array(h),ic=new Uint8Array(w);
qr.forEach(r=>ir[r]=1);qc.forEach(c=>ic[c]=1);
while(qr.length||qc.length){
while(qr.length){let r=qr.pop();ir[r]=0;let f=L(g.subarray(r*w,r*w+w),R[r]);if(!f)return false;
for(let c=0;c<w;c++)if(f[c]>=0&&g[r*w+c]!=f[c]){g[r*w+c]=f[c];if(!ic[c]){ic[c]=1;qc.push(c)}}}
while(qc.length){let c=qc.pop();ic[c]=0;let a=new Array(h);for(let r=0;r<h;r++)a[r]=g[r*w+c];
let f=L(a,C[c]);if(!f)return false;for(let r=0;r<h;r++)if(f[r]>=0&&g[r*w+c]!=f[r]){g[r*w+c]=f[r];if(!ir[r]){ir[r]=1;qr.push(r)}}}}
return true};
const B=(g,w,h,R,C,n,s)=>{const N=w*h,sg=x=>1/(1+Math.exp(-x));
let r=s?s.r.slice():new Float64Array(N),c=s?s.c.slice():new Float64Array(N);
for(let t=0;t<n;t++){let nr=new Float64Array(N);
for(let y=0;y<h;y++){const a=g.slice(y*w,y*w+w),u=new Array(w);for(let x=0;x<w;x++)u[x]=sg(c[y*w+x]);
const q=Z(a,R[y],u);if(!q)return null;
for(let x=0;x<w;x++)nr[y*w+x]=a[x]>=0?a[x]?30:-30:Math.log(q[x]/(1-q[x]))-c[y*w+x]}
let nc=new Float64Array(N);
for(let x=0;x<w;x++){const a=new Array(h);for(let y=0;y<h;y++)a[y]=g[y*w+x];
const u=new Array(h);for(let y=0;y<h;y++)u[y]=sg(nr[y*w+x]);
const q=Z(a,C[x],u);if(!q)return null;
for(let y=0;y<h;y++)nc[y*w+x]=a[y]>=0?a[y]?30:-30:Math.log(q[y]/(1-q[y]))-nr[y*w+x]}
let m=0;for(let i=0;i<N;i++){m=Math.max(m,Math.abs(nr[i]-r[i]),Math.abs(nc[i]-c[i]));r[i]=.5*r[i]+.5*nr[i];c[i]=.5*c[i]+.5*nc[i]}
if(m<.02)break}
const o={r,c,bel:new Float64Array(N)};
for(let i=0;i<N;i++)o.bel[i]=g[i]>=0?g[i]:sg(r[i]+c[i]);
return o};
let BK=0,NN=0;
const S=(g,w,h,R,C,s,sr,sc)=>{if(++NN>3e4)throw 0;if(!G(g,w,h,R,C,sr,sc))return null;
let bi=-1,bc=-1;
for(let i=0;i<g.length;i++)if(g[i]<0){const t=Math.abs(s.bel[i]-.5);if(t>bc){bc=t;bi=i}}
if(bi<0)return g;
if(BK>=100){BK=0;const nb=B(g,w,h,R,C,6,s);if(nb){s.r=nb.r;s.c=nb.c;for(let i=0;i<g.length;i++)if(g[i]<0)s.bel[i]=nb.bel[i]}}
const v=s.bel[bi]>.5?1:0;
let u=g.slice();u[bi]=v;let q=S(u,w,h,R,C,s,[(bi/w)|0],[bi%w]);if(q)return q;
BK++;g[bi]=1-v;return S(g,w,h,R,C,s,[(bi/w)|0],[bi%w])};
const V=t=>{let s=t.trim().split("\n").map(x=>x.trim().split(/\s+/).map(Number));let w=s[0][0],h=s[0][1],R=[],C=[];
for(let r=0;r<h;r++)R.push(s[1+r][0]?s[1+r]:[]);for(let c=0;c<w;c++)C.push(s[1+h+c][0]?s[1+h+c]:[]);
let g=new Int8Array(w*h).fill(-1);G(g,w,h,R,C);BK=0;NN=0;
let st=B(g,w,h,R,C,25,null)||{r:new Float64Array(w*h),c:new Float64Array(w*h),bel:new Float64Array(w*h).fill(.5)};
let r;try{r=S(g,w,h,R,C,st)}catch(e){r=null}
if(!r){r=new Int8Array(w*h);for(let i=0;i<r.length;i++)r[i]=g[i]>=0?g[i]:st.bel[i]>.5?1:0}
return Array.from({length:h},(_,y)=>Array.from({length:w},(_,x)=>r[y*w+x]?"#":".").join("")).join("\n")+"\n"};
for(let i=1;i<=10;i++){let d="i"+String(i).padStart(3,"0");M(O+"/"+d,{recursive:true});W(O+"/"+d+"/solution.txt",V(R(I+"/"+d+"/puzzle.txt","utf8")))}
