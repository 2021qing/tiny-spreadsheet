import * as io from 'node:fs';

const [dE,vE,rE,nE,aE,uE,cE]='#DIV/0!,#VALUE!,#REF!,#NAME?,#N/A,#NUM!,#CIRC!'.split(',').map(e=>({e}));
const TF=['FALSE','TRUE'],CMPS=['=','<>','<','>','<=','>='],colAt=s=>s.charCodeAt(0)-65,memo=new Map();
const pr=o=>o=='&'?2:o=='+'||o=='-'?3:o=='*'||o=='/'?4:o=='^'?5:+CMPS.includes(o);
const isN=v=>typeof v=='number',isS=v=>typeof v=='string',isB=v=>typeof v=='boolean';
const bail=f=>{throw f;},tryEv=fn=>{try{return fn();}catch(x){return x?.e?x:bail(x);}};
const rkOf=v=>isN(v)?0:isS(v)?1:2,fin=n=>Number.isFinite(n)?n||0:bail(uE),okS=s=>s<61||s>2958465?bail(uE):s;
const asN=v=>{
 if(isN(v))return v;if(v===null)return 0;if(isB(v))return+v;
 const t=v.trim(),pc=t.endsWith('%'),s=pc?t.slice(0,-1).trimEnd():t;
 return/^[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?$/i.test(s)?(pc?+s/100:+s):bail(vE);
};
const asS=v=>isS(v)?v:v===null?'':isB(v)?TF[+v]:v?+v.toPrecision(15)+'':'0';
const asB=v=>isB(v)?v:v===null?false:isN(v)?!!v:TF.includes(v=v.toUpperCase())?v>'G':bail(vE);
const cmpV=(l,r)=>{
 if(l===null)l=isN(r)?0:isS(r)?'':false;if(r===null)r=isN(l)?0:isS(l)?'':false;
 return rkOf(l)-rkOf(r)||(isS(l)&&(l=l.toLowerCase(),r=r.toLowerCase()),l<r?-1:+(l>r));
};

function parseE(src){
 let p=0,m;
 const ws=()=>{while(src[p]<=' ')p++;};
 const atom=()=>{
  ws();const ch=src[p],rem=src.slice(p);
  if(ch=='('){p++;const e=infix(1);ws();return p++,e;}
  if(ch=='"'){let s='';for(p++;p<src.length;)if(src[p++]!='"'||src[p]=='"'&&p++)s+=src[p-1];else break;return{k:'v',v:s};}
  if(m=/^\d+(\.\d+)?/.exec(rem))return p+=m[0].length,{k:'v',v:+m[0]};
  if(m=/^\$?([A-Z])\$?([1-9]\d{0,2})(?::\$?([A-Z])\$?([1-9]\d{0,2}))?(?![\w.(])/.exec(rem)){
   p+=m[0].length;const ca=colAt(m[1]),ra=+m[2],sp=!!m[3],cb=sp?colAt(m[3]):ca,rb=sp?+m[4]:ra;
   return{k:'b',x:ca<cb?ca:cb,y:ra<rb?ra:rb,X:ca>cb?ca:cb,Y:ra>rb?ra:rb,sp};
  }
  m=/^[A-Za-z_][\w.]*/.exec(rem);const id=m[0].toUpperCase();p+=m[0].length;ws();
  if(src[p]!='(')return{k:'v',v:TF.includes(id)?id>'G':nE};
  const a=[];p++;
  if(ws(),src[p]!=')')do a.push(infix(1)),ws();while(src[p]==','&&++p);
  return p++,{k:'c',fn:id,a};
 };
 const pre=()=>(ws(),src[p]=='-'||src[p]=='+'?{k:'u',s:src[p++],x:pre()}:atom());
 const pct=()=>{let b=pre();while(ws(),src[p]=='%')p++,b={k:'u',s:'%',x:b};return b;};
 const infix=mp=>{
  let l=pct(),op,rk;
  while((ws(),op=src.slice(p,p+2),op=CMPS.includes(op)?op:src[p],rk=pr(op))>=mp)p+=op.length,l={k:'i',o:op,l,r:infix(rk+1)};
  return l;
 };
 return infix(1);
}

function evalSheet(raw){
 const slots=new Map(),fs=[];
 for(const l of raw.split('\n')){
  if(!l)continue;
  const t=l.indexOf('\t'),ref=l.slice(0,t),b=l.slice(t+1),c=colAt(ref),r=+ref.slice(1),k=r*32+c;
  if(b[0]=='='){
   const s=b.slice(1);let e=memo.get(s);e||memo.set(s,e=parseE(s));
   const n={ref,c,r,e,o:[]};slots.set(k,n);fs.push(n);
  }else slots.set(k,{v:b[0]=="'"?b.slice(1):TF.includes(b)?b>'G':/^-?\d+(\.\d+)?$/.test(b)?+b||0:b});
 }
 for(const f of fs){
  const walk=e=>e.k=='b'?fs.forEach(g=>g.c>=e.x&&g.c<=e.X&&g.r>=e.y&&g.r<=e.Y&&f.o.push(g)):e.k=='u'?walk(e.x):e.k=='i'?(walk(e.l),walk(e.r)):e.k=='c'&&e.a.forEach(walk);
  walk(f.e);
 }
 for(const f of fs){
  const vis=new Set(),dfs=u=>u.o.some(v=>v==f||!vis.has(v)&&vis.add(v)&&dfs(v));
  f.cyc=dfs(f);
 }
 const getR=(c,r,s=slots.get(r*32+c))=>!s?null:s.cyc?cE:s.v===undefined?s.v=tryEv(()=>ev(s.e))??0:s.v;
 const getV=(c,r,v=getR(c,r))=>v?.e?bail(v):v;
 const rect=(q,fn=getV)=>{const o=[];for(let r=q.y;r<=q.Y;r++)for(let c=q.x;c<=q.X;c++)o.push(fn(c,r));return o;};
 const chk=(a,lo,hi=lo)=>(a.length<lo||a.length>hi)&&bail(vE),box=e=>e.k=='b'?e:bail(vE);
 const evI=e=>Math.trunc(asN(ev(e)))||0,req=e=>{const v=ev(e);return v===null?bail(aE):v;};
 const nums=a=>{const xs=[];for(const x of a)x.k=='b'?rect(x).forEach(v=>isN(v)&&xs.push(v)):xs.push(asN(ev(x)));return xs;};
 const seek=(k,l,m)=>{
  const rk=rkOf(k);let h=-1;
  for(let i=0;i<l.length;i++){
   const x=l[i];if(x===null||x?.e||rkOf(x)!=rk)continue;
   const c=cmpV(x,k);if(!m){if(!c)return i;}else if(m>0?c<=0:c>=0)h=i;else break;
  }
  return h;
 };
 const cut=(a,fl)=>{chk(a,1,2);const s=asS(ev(a[0])),n=a[1]?evI(a[1]):1;return n<0?bail(vE):fl?s.slice(0,n):n?s.slice(-n):'';};
 const dpart=(a,i)=>{chk(a,1);const dt=new Date((okS(Math.floor(asN(ev(a[0]))))-25569)*864e5);return[dt.getUTCFullYear(),dt.getUTCMonth()+1,dt.getUTCDate()][i];};
 const agg=(a,op)=>{
  const xs=nums(a);if(!op)return fin(xs.reduce((s,x)=>s+x,0));
  if(op==1)return xs.length?fin(xs.reduce((s,x)=>s+x,0)/xs.length):bail(dE);
  return xs.length?xs.reduce((m,x)=>(op>2?x>m:x<m)?x:m)||0:0;
 };
 const ops={
  SUM:a=>agg(a,0),AVERAGE:a=>agg(a,1),MIN:a=>agg(a,2),MAX:a=>agg(a,3),
  COUNT:a=>{let n=0;for(const x of a)x.k=='b'?rect(x,getR).forEach(v=>isN(v)&&n++):tryEv(()=>asN(req(x)))?.e||n++;return n;},
  IF:a=>(chk(a,2,3),asB(ev(a[0]))?ev(a[1]):a[2]?ev(a[2]):false),
  VLOOKUP:a=>{chk(a,3,4);const k=req(a[0]),q=box(a[1]),col=evI(a[2]),ap=a[3]?asB(ev(a[3])):true,h=col<1?bail(vE):col>q.X-q.x+1?bail(rE):seek(k,rect({...q,X:q.x},getR),+ap);return h<0?bail(aE):getV(q.x+col-1,q.y+h);},
  INDEX:a=>{chk(a,2,3);const q=box(a[0]);let r=evI(a[1]),c=a[2]?evI(a[2]):1;if(!a[2]&&q.y==q.Y&&q.X>q.x)c=r,r=1;return r<1||c<1?bail(vE):r>q.Y-q.y+1||c>q.X-q.x+1?bail(rE):getV(q.x+c-1,q.y+r-1);},
  MATCH:a=>{chk(a,2,3);const k=req(a[0]),q=box(a[1]),m=a[2]?Math.sign(evI(a[2])):1,h=q.y!=q.Y&&q.x!=q.X?bail(aE):seek(k,rect(q,getR),m);return h<0?bail(aE):h+1;},
  CONCAT:a=>{let s='';for(const x of a)for(const v of x.k=='b'?rect(x):[ev(x)])s+=asS(v);return s;},
  LEFT:a=>cut(a,1),RIGHT:a=>cut(a,0),LEN:a=>(chk(a,1),asS(ev(a[0])).length),
  DATE:a=>{chk(a,3);const y=evI(a[0]),m=evI(a[1]),d=evI(a[2]);return y<1900||y>9999?bail(uE):okS(Date.UTC(y,m-1,d)/864e5+25569);},
  YEAR:a=>dpart(a,0),MONTH:a=>dpart(a,1),DAY:a=>dpart(a,2)
 };
 function ev(e){
  if(e.k=='v')return e.v?.e?bail(e.v):e.v;
  if(e.k=='b')return e.sp?bail(vE):getV(e.x,e.y);
  if(e.k=='u'){const v=ev(e.x);return e.s=='+'?v:e.s=='%'?asN(v)/100:-asN(v)||0;}
  if(e.k=='c')return Object.hasOwn(ops,e.fn)?ops[e.fn](e.a):bail(nE);
  const o=e.o;if(o=='&')return asS(ev(e.l))+asS(ev(e.r));
  if(pr(o)==1){const d=cmpV(ev(e.l),ev(e.r));return[!d,!!d,d<0,d>0,d<=0,d>=0][CMPS.indexOf(o)];}
  const l=asN(ev(e.l)),r=asN(ev(e.r));
  return fin(o=='+'?l+r:o=='-'?l-r:o=='*'?l*r:o=='/'?r?l/r:bail(dE):!l&&!r?bail(uE):!l&&r<0?bail(dE):l**r);
 }
 let out='';
 for(const f of fs){
  const v=getR(f.c,f.r);
  out+=f.ref+'\t'+(v?.e||(isB(v)?TF[+v]:isS(v)?JSON.stringify(v):(v||0)+''))+'\n';
 }
 return out;
}

const src=process.env.MAKEFUN_INPUT_DIR??'/input',dst=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const d of io.readdirSync(src).sort()){
 io.mkdirSync(dst+'/'+d,{recursive:true});
 io.writeFileSync(dst+'/'+d+'/values.txt',evalSheet(io.readFileSync(src+'/'+d+'/workbook.txt','utf8')));
}
