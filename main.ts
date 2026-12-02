import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const U=0,F=1,E=2;
function R(t){const l=t.trim().split('\n'),[W,H]=l[0].split(' ').map(Number),c=s=>s.trim()==='0'?[]:s.trim().split(/\s+/).map(Number);return{W,H,rows:l.slice(1,1+H).map(c),cols:l.slice(1+H,1+H+W).map(c)}}
let _fe=new Int32Array(128),_ff=new Int32Array(128),_fill=new Int32Array(128),_pref=new Uint8Array(4096),_suf=new Uint8Array(4096);
function S(ln,cl,out){
const L=ln.length,k=cl.length,W1=L+1,W2=L+2;
if(_fe.length<W1){_fe=new Int32Array(W1*2);_ff=new Int32Array(W1*2);_fill=new Int32Array(W1*2)}
if(_pref.length<(k+1)*W2){_pref=new Uint8Array((k+1)*W2*2);_suf=new Uint8Array((k+1)*W2*2)}
const fe=_fe,ff=_ff,pref=_pref,suf=_suf,fill=_fill;
pref.fill(0,0,(k+1)*W1);suf.fill(0,0,(k+1)*W2);fill.fill(0,0,W1);
fe[0]=0;ff[0]=0;
for(let i=0;i<L;i++){fe[i+1]=fe[i]+(ln[i]===E?1:0);ff[i+1]=ff[i]+(ln[i]===F?1:0)}
const noE=(a,b)=>fe[b]-fe[a]===0,noF=(a,b)=>ff[b]-ff[a]===0;
for(let i=0;i<=L;i++)pref[i]=noF(0,i)?1:0;
for(let j=1;j<=k;j++){const len=cl[j-1];for(let i=1;i<=L;i++){let ok=ln[i-1]!==F&&pref[j*W1+i-1]===1;const s=i-len;if(!ok&&s>=0&&noE(s,i)){if(j===1)ok=pref[s]===1;else ok=s>=1&&ln[s-1]!==F&&pref[(j-1)*W1+s-1]===1}pref[j*W1+i]=ok?1:0}}
if(pref[k*W1+L]!==1)return false;
for(let i=0;i<=L;i++)suf[k*W2+i]=noF(i,L)?1:0;
for(let j=k-1;j>=0;j--){const len=cl[j];for(let i=L-1;i>=0;i--){let ok=ln[i]!==F&&suf[j*W2+i+1]===1;const e=i+len;if(!ok&&e<=L&&noE(i,e)){if(j===k-1)ok=suf[k*W2+e]===1;else ok=e<L&&ln[e]!==F&&suf[(j+1)*W2+e+1]===1}suf[j*W2+i]=ok?1:0}}
for(let j=0;j<k;j++){const len=cl[j];for(let s=0;s+len<=L;s++){if(!noE(s,s+len))continue;const before=j===0?pref[s]===1:s>=1&&ln[s-1]!==F&&pref[j*W1+s-1]===1;if(!before)continue;const e=s+len,after=j===k-1?suf[k*W2+e]===1:e<L&&ln[e]!==F&&suf[(j+1)*W2+e+1]===1;if(!after)continue;fill[s]++;fill[e]--}}
let run=0;
for(let c=0;c<L;c++){run+=fill[c];const canF=run>0;let canE=false;for(let j=0;j<=k;j++){if(pref[j*W1+c]===1&&suf[j*W2+c+1]===1){canE=true;break}}
if(ln[c]===F){if(!canF)return false;out[c]=F;continue}
if(ln[c]===E){if(!canE)return false;out[c]=E;continue}
if(!canF&&!canE)return false;out[c]=canF&&canE?U:canF?F:E}
return true}
function K(ln,cl){let j=0,run=0;for(let i=0;i<=ln.length;i++){const f=i<ln.length&&ln[i]===F;if(f)run++;else if(run>0){if(j>=cl.length||cl[j]!==run)return false;j++;run=0}}return j===cl.length}
function T(P,g,st,seed=-1){
const{W,H,rows,cols}=P,rd=new Uint8Array(H),cd=new Uint8Array(W);
if(seed<0){rd.fill(1);cd.fill(1)}else{rd[(seed/W)|0]=1;cd[seed%W]=1}
const rb=new Int8Array(W),ro=new Int8Array(W),cb=new Int8Array(H),co=new Int8Array(H);
for(let more=true;more;){more=false;
for(let y=0;y<H;y++){if(!rd[y])continue;rd[y]=0;let unk=0;for(let x=0;x<W;x++){rb[x]=g[y*W+x];if(rb[x]===U)unk++}
if(unk===0){if(!K(rb,rows[y]))return 2;continue}
st.work++;if(st.work>st.budget)return 1;if(!S(rb,rows[y],ro))return 2;let done=true;
for(let x=0;x<W;x++){if(ro[x]!==rb[x]){g[y*W+x]=ro[x];cd[x]=1;more=true}if(ro[x]===U)done=false}
if(done&&!K(ro,rows[y]))return 2}
for(let x=0;x<W;x++){if(!cd[x])continue;cd[x]=0;let unk=0;for(let y=0;y<H;y++){cb[y]=g[y*W+x];if(cb[y]===U)unk++}
if(unk===0){if(!K(cb,cols[x]))return 2;continue}
st.work++;if(st.work>st.budget)return 1;if(!S(cb,cols[x],co))return 2;let done=true;
for(let y=0;y<H;y++){if(co[y]!==cb[y]){g[y*W+x]=co[y];rd[y]=1;more=true}if(co[y]===U)done=false}
if(done&&!K(co,cols[x]))return 2}}
for(let i=0;i<g.length;i++)if(g[i]===U)return 1;return 0}
let _pq=new Float64Array(128),_zq=new Int32Array(128),_pe=new Float64Array(128),_ze=new Int32Array(128),_WF=new Float64Array(4096),_WB=new Float64Array(4096),_wd=new Float64Array(128);
function M(ln,cl,q,out){
const L=ln.length,k=cl.length,W1=L+1,W2=L+2;
if(_pq.length<W1){_pq=new Float64Array(W1*2);_zq=new Int32Array(W1*2);_pe=new Float64Array(W1*2);_ze=new Int32Array(W1*2);_wd=new Float64Array(W1*2)}
if(_WF.length<(k+1)*W2){_WF=new Float64Array((k+1)*W2*2);_WB=new Float64Array((k+1)*W2*2)}
const pq=_pq,zq=_zq,pe=_pe,ze=_ze,F=_WF,B=_WB,df=_wd;
F.fill(0,0,(k+1)*W1);B.fill(0,0,(k+1)*W2);df.fill(0,0,W1);
pq[0]=1;pe[0]=1;zq[0]=0;ze[0]=0;
for(let i=0;i<L;i++){const a=q[i],b=1-q[i];pq[i+1]=pq[i]*(a>0?a:1);zq[i+1]=zq[i]+(a===0?1:0);pe[i+1]=pe[i]*(b>0?b:1);ze[i+1]=ze[i]+(b===0?1:0)}
const pQ=(a,b)=>zq[b]-zq[a]>0?0:pq[b]/pq[a],pE=(a,b)=>ze[b]-ze[a]>0?0:pe[b]/pe[a];
for(let i=0;i<=L;i++)F[i]=pE(0,i);
for(let j=1;j<=k;j++){const len=cl[j-1];for(let i=1;i<=L;i++){let v=F[j*W1+i-1]*(1-q[i-1]);const s=i-len;if(s>=0){const blk=pQ(s,i);if(blk>0){if(j===1)v+=F[s]*blk;else if(s>=1)v+=F[(j-1)*W1+s-1]*(1-q[s-1])*blk}}F[j*W1+i]=v}}
const Z=F[k*W1+L];if(Z===0)return 0;
for(let i=0;i<=L;i++)B[k*W2+i]=pE(i,L);
for(let j=k-1;j>=0;j--){const len=cl[j];for(let i=L-1;i>=0;i--){let v=B[j*W2+i+1]*(1-q[i]);const e=i+len;if(e<=L){const blk=pQ(i,e);if(blk>0){if(j===k-1)v+=blk*B[k*W2+e];else if(e<L)v+=blk*(1-q[e])*B[(j+1)*W2+e+1]}}B[j*W2+i]=v}}
for(let j=0;j<k;j++){const len=cl[j];for(let s=0;s+len<=L;s++){const blk=pQ(s,s+len);if(blk===0)continue;const e=s+len,before=j===0?F[s]:s>=1?F[j*W1+s-1]*(1-q[s-1]):0;if(before===0)continue;const after=j===k-1?B[k*W2+e]:e<L?(1-q[e])*B[(j+1)*W2+e+1]:0;if(after===0)continue;const w=before*blk*after;df[s]+=w;df[e]-=w}}
let run=0;for(let c=0;c<L;c++){run+=df[c];out[c]=run/Z}return Z}
const C=(v,lo,hi)=>v<lo?lo:v>hi?hi:v;
function B(P,g,iters,st,initR,initC){
const{W,H,rows,cols}=P,n=W*H,rM=initR?initR.slice():new Float64Array(n).fill(0.5),cM=initC?initC.slice():new Float64Array(n).fill(0.5),q=new Float64Array(128),out=new Float64Array(128),ln=new Int8Array(128);
for(let it=0;it<iters;it++){let ch=0;
for(let y=0;y<H;y++){for(let x=0;x<W;x++){ln[x]=g[y*W+x];q[x]=g[y*W+x]===F?1:g[y*W+x]===E?0:C(cM[y*W+x],1e-3,1-1e-3)}
if(M(ln.subarray(0,W),rows[y],q,out)===0)return null;st.work+=5;
for(let x=0;x<W;x++){if(g[y*W+x]!==U)continue;const qc=C(cM[y*W+x],1e-3,1-1e-3),m1=C(out[x]/qc,1e-9,1e9),m0=C((1-out[x])/(1-qc),1e-9,1e9),nv=C(m1/(m1+m0),1e-6,1-1e-6),v=0.5*rM[y*W+x]+0.5*nv;ch=Math.max(ch,Math.abs(v-rM[y*W+x]));rM[y*W+x]=v}}
for(let x=0;x<W;x++){for(let y=0;y<H;y++){ln[y]=g[y*W+x];q[y]=g[y*W+x]===F?1:g[y*W+x]===E?0:C(rM[y*W+x],1e-3,1-1e-3)}
if(M(ln.subarray(0,H),cols[x],q,out)===0)return null;st.work+=5;
for(let y=0;y<H;y++){if(g[y*W+x]!==U)continue;const qr=C(rM[y*W+x],1e-3,1-1e-3),m1=C(out[y]/qr,1e-9,1e9),m0=C((1-out[y])/(1-qr),1e-9,1e9),nv=C(m1/(m1+m0),1e-6,1-1e-6),v=0.5*cM[y*W+x]+0.5*nv;ch=Math.max(ch,Math.abs(v-cM[y*W+x]));cM[y*W+x]=v}}
if(ch<1e-4)break}
return[rM,cM]}
function b(rM,cM,g,i){if(g[i]===F)return 1;if(g[i]===E)return 0;const a=rM[i]*cM[i],c=(1-rM[i])*(1-cM[i]);return a/(a+c)}
function V(P,g,st,depth,order,oi,changed,rM,cM){
st.nodes++;if(st.work>st.budget){st.out=true;return false}
const s=T(P,g,st,changed);if(st.work>st.budget){st.out=true;return false}
if(s===2)return false;if(s===0)return true;
let cell=-1,v=F;
for(;;){if(!order||depth%32===0){const m=B(P,g,depth===0?25:8,st,rM,cM);if(!m)return false;rM=m[0];cM=m[1];if(st.work>st.budget){st.out=true;return false}
order=[];for(let i=0;i<g.length;i++)if(g[i]===U)order.push(i);order.sort((a,c)=>Math.abs(b(rM,cM,g,c)-0.5)-Math.abs(b(rM,cM,g,a)-0.5));oi=0}
let at=-1;for(let i=oi;i<order.length;i++){if(g[order[i]]===U){at=i;break}}
if(at<0){order=null;continue}
cell=order[at];v=b(rM,cM,g,cell)>=0.5?F:E;oi=at+1;break}
for(const w of[v,3-v]){const t=g.slice();t[cell]=w;if(V(P,t,st,depth+1,order,oi,cell,rM,cM)){g.set(t);return true}if(st.out)return false}
return false}
const BUDGET=600000;
function O(P){
const{W,H}=P,g=new Int8Array(W*H),st={work:0,budget:BUDGET,out:false,nodes:0};
V(P,g,st,0,null,0,-1);
const lines=[];for(let y=0;y<H;y++){let s='';for(let x=0;x<W;x++)s+=g[y*W+x]===F?'#':'.';lines.push(s)}
return lines.join('\n')+'\n'}
function main(){
const inputDir=process.env.MAKEFUN_INPUT_DIR||'/input',outputDir=process.env.MAKEFUN_OUTPUT_DIR||'/output';
mkdirSync(outputDir,{recursive:true});
for(const id of readdirSync(inputDir).sort()){
const P=R(readFileSync(join(inputDir,id,'puzzle.txt'),'utf8'));
mkdirSync(join(outputDir,id),{recursive:true});
writeFileSync(join(outputDir,id,'solution.txt'),O(P))}}
main();
