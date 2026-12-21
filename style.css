const $=id=>document.getElementById(id),cv=$('c'),g=cv.getContext('2d');
const W=800,H=400,R=11,M=40,MAX=20;
const POCKETS=[[0,0],[400,-4],[800,0],[0,400],[400,404],[800,400]];
const COLORS=['#f8f5ea','#f7c200','#1152c4','#d3251d','#5b2a92','#f0690c','#0b7d45','#82202a','#161616'];
let S,me=0,mode=null,conn=null,peer=null,moving=false,shot=null,drag=null,remoteAim=null,lastSend=0;

/* ラックは毎回、並び順とすき間を少し変える。作った側の状態を送るので両端末で一致する */
function shuffle(a){for(let i=a.length-1;i>0;i--){const j=Math.random()*(i+1)|0;[a[i],a[j]]=[a[j],a[i]]}return a}
function newState(game=8){
  const balls=[{n:0,x:200,y:200,vx:0,vy:0,out:false}],jit=()=>(Math.random()-.5)*.8;
  const rx=580+(Math.random()-.5)*120,ry=200; /* ラックの位置は左右だけ±60変える */
  const add=(n,row,off)=>balls.push({n,x:rx+row*19.15+jit(),y:ry+off*22.1+jit(),vx:0,vy:0,out:false});
  if(game===9){ /* 先頭は1番、中央は9番 */
    const o=shuffle([2,3,4,5,6,7,8]);o.unshift(1);o.splice(4,0,9);
    [[0,0],[1,-.5],[1,.5],[2,-1],[2,0],[2,1],[3,-.5],[3,.5],[4,0]].forEach((p,i)=>add(o[i],...p));
  }else{ /* 8番は中央、奥の両角はソリッドとストライプを1個ずつ */
    const so=shuffle([1,2,3,4,5,6,7]),st=shuffle([9,10,11,12,13,14,15]);
    const corner=shuffle([so.pop(),st.pop()]),o=shuffle([...so,...st]);
    o.splice(4,0,8);o.splice(10,0,corner[0]);o.push(corner[1]);
    let k=0;
    for(let row=0;row<5;row++)for(let i=0;i<=row;i++)add(o[k++],row,i-row/2);
  }
  return{game,balls,turn:0,group:[null,null],inHand:false,winner:null,breaking:true,note:'ブレイクショット'};
}
const lowest=()=>Math.min(...S.balls.filter(b=>b.n&&!b.out).map(b=>b.n));
function legal(n){
  if(S.game===9)return n===lowest();
  const own=S.group[S.turn];
  return own?(left(own)?type(n)===own:n===8):n!==8;
}
function spot(b,x=580,y=200){
  b.out=false;b.x=x;b.y=y;
  while(S.balls.some(o=>o!==b&&!o.out&&Math.hypot(o.x-b.x,o.y-b.y)<2*R))b.x+=2;
}
const type=n=>n===0||n===8?null:n<8?'solid':'stripe';
const left=t=>S.balls.filter(b=>!b.out&&type(b.n)===t).length;
const label=t=>t==='solid'?'ソリッド(1〜7)':'ストライプ(9〜15)';

/* 両端末が同じ計算をするので、送るのはショットの速度だけでよい(四則演算とsqrtのみ) */
/* 1フレームを16分割(960Hz)して計算。vは移動速度、wは回転(転がりに換算した速度) */
const DT=1/16,SLIDE=.12;
const CUSHIONS=[];
for(const x of [0,400]){
  CUSHIONS.push([[x+20,-13],[x+34,0],[x+366,0],[x+380,-13]],[[x+20,413],[x+34,400],[x+366,400],[x+380,413]]);
}
CUSHIONS.push([[-13,20],[0,34],[0,366],[-13,380]],[[813,20],[800,34],[800,366],[813,380]]);
const SEGS=CUSHIONS.flatMap(c=>[[c[0],c[1]],[c[1],c[2]],[c[2],c[3]]]);
function cushion(b){
  for(const [[x1,y1],[x2,y2]] of SEGS){
    const ex=x2-x1,ey=y2-y1,t=Math.max(0,Math.min(1,((b.x-x1)*ex+(b.y-y1)*ey)/(ex*ex+ey*ey)));
    let nx=b.x-x1-ex*t,ny=b.y-y1-ey*t;const d=Math.sqrt(nx*nx+ny*ny);
    if(d>=R||d===0)continue;
    nx/=d;ny/=d;b.x+=nx*(R-d);b.y+=ny*(R-d);
    const vn=b.vx*nx+b.vy*ny;
    if(vn>=0)continue;
    const tx=(b.vx-vn*nx)*.96,ty=(b.vy-vn*ny)*.96,wn=b.wx*nx+b.wy*ny;
    b.vx=tx-vn*nx*.82;b.vy=ty-vn*ny*.82;
    b.wx-=1.3*wn*nx;b.wy-=1.3*wn*ny;
    if(vn<-1)snd(320,-vn/30);
  }
}
function friction(b){
  const sx=b.vx-b.wx,sy=b.vy-b.wy,slip=Math.sqrt(sx*sx+sy*sy);
  if(slip>3.5*SLIDE*DT){ /* 滑り:引き球・押し球はここで効く */
    const k=SLIDE*DT/slip;
    b.vx-=sx*k;b.vy-=sy*k;b.wx+=2.5*sx*k;b.wy+=2.5*sy*k;
  }else{ /* 転がり */
    b.vx-=sx/3.5;b.vy-=sy/3.5;
    const v=Math.sqrt(b.vx*b.vx+b.vy*b.vy),dec=(.016+.008*v)*DT,k=v>dec?(v-dec)/v:0;
    b.vx*=k;b.vy*=k;b.wx=b.vx;b.wy=b.vy;
  }
}
function step(){
  const live=S.balls.filter(b=>!b.out);
  for(const b of live){
    b.x+=b.vx*DT;b.y+=b.vy*DT;
    friction(b);
    if(POCKETS.some(p=>(b.x-p[0])**2+(b.y-p[1])**2<441)||b.x<-8||b.x>W+8||b.y<-8||b.y>H+8){
      b.out=true;b.vx=b.vy=b.wx=b.wy=0;shot.potted.push(b.n);if(b.n===8)shot.at8=POCKETS.findIndex(q=>Math.hypot(b.x-q[0],b.y-q[1])<30);
      drops.push({x:b.x,y:b.y,n:b.n,t:1});snd(140,.6);fx.push({x:b.x,y:b.y,t:1,col:'#ffe08a',ring:true});continue;
    }
    if(b.x<R+1||b.x>W-R-1||b.y<R+1||b.y>H-R-1)cushion(b);
  }
  for(let i=0;i<live.length;i++)for(let j=i+1;j<live.length;j++){
    const a=live[i],b=live[j];
    if(a.out||b.out)continue;
    let dx=b.x-a.x,dy=b.y-a.y;const d=Math.sqrt(dx*dx+dy*dy);
    if(d>=2*R||d===0)continue;
    if(a.n===0&&shot.first===null)shot.first=b.n;
    dx/=d;dy/=d;
    const push=(2*R-d)/2;
    a.x-=dx*push;a.y-=dy*push;b.x+=dx*push;b.y+=dy*push;
    const rel=(a.vx-b.vx)*dx+(a.vy-b.vy)*dy;
    if(rel>0){
      const p=rel*.975;a.vx-=p*dx;a.vy-=p*dy;b.vx+=p*dx;b.vy+=p*dy;
      if(rel>.3)snd(1800,rel/20);
      if(rel>3)spark((a.x+b.x)/2,(a.y+b.y)/2,rel|0,'#fff6c8',2.5);
    }
  }
  if(live.every(b=>b.out||(!b.vx&&!b.vy&&!b.wx&&!b.wy)))resolve();
}

function resolve(){
  moving=false;
  const p=S.turn,o=1-p,cue=S.balls[0],eight=S.balls.find(b=>b.n===8),objsAll=shot.potted.filter(n=>n);
  if(mode==='practice'){
    if(cue.out)spot(cue,200,200);
    S.inHand=true;S.breaking=false;S.note=objsAll.length?'ナイスショット':'手球はドラッグで移動できます';return;
  }
  if(S.game===9){
    const foul=cue.out||shot.first!==shot.low;
    if(shot.potted.includes(9)){
      if(!foul){S.winner=p;S.note='9番が落ちました';return}
      spot(S.balls.find(b=>b.n===9));
    }
    const keep=!foul&&objsAll.length>0;
    S.breaking=false;S.inHand=foul;
    if(cue.out)spot(cue,200,200);
    if(!keep)S.turn=o;
    S.note=foul?'ファウル!手球を自由に置けます':keep?'続けて打てます':'交代';return;
  }
  const own=S.group[p];
  let foul=cue.out||shot.first===null;
  if(own&&shot.first!==null){
    if(shot.cleared?shot.first!==8:type(shot.first)!==own)foul=true;
  }else if(!own&&shot.first===8)foul=true;
  if(shot.potted.includes(8)){
    if(S.breaking){spot(eight)}
    else{
      const miss=shot.need&&shot.at8!==shot.call;
      S.winner=shot.cleared&&!foul&&!miss?p:o;
      S.note=miss?'指定と違うポケットです':'8番が落ちました';return;
    }
  }
  const objs=shot.potted.filter(n=>type(n));
  if(!own&&!foul&&!S.breaking&&objs.length){
    S.group[p]=type(objs[0]);S.group[o]=S.group[p]==='solid'?'stripe':'solid';
  }
  const keep=!foul&&objs.some(n=>!S.group[p]||type(n)===S.group[p]);
  S.breaking=false;
  S.inHand=foul;
  if(cue.out)spot(cue,200,200);
  if(!keep)S.turn=o;
  S.note=foul?'ファウル!手球を自由に置けます':keep?'ポケット成功、続けて打てます':'交代';
}

function fire(vx,vy,sp){
  if(!replay&&mode!=='practice')history_.push({s:JSON.stringify(S),vx,vy,sp});
  const own=S.group[S.turn];
  shot={vx,vy,sp,need:needCall(),call:S.call,at8:-1,low:lowest(),first:null,potted:[],cleared:!!own&&left(own)===0};
  const sp0=Math.hypot(vx,vy)||1;strike={x:S.balls[0].x,y:S.balls[0].y,ux:vx/sp0,uy:vy/sp0,t:1,cue:cueFor(S.turn)};
  S.call=null;S.shots=(S.shots||0)+1;
  for(const b of S.balls)b.wx=b.wy=0;
  const c=S.balls[0],k=sp>0?1.4:sp<0?-1:0;
  c.vx=vx;c.vy=vy;c.wx=vx*k;c.wy=vy*k;S.inHand=false;moving=true;remoteAim=null;
}
const myTurn=()=>mode&&!replay&&!moving&&S.winner===null&&(mode==='local'||mode==='practice'||(mode==='cpu'&&S.turn===0)||(conn&&conn.open&&S.turn===me));
const send=m=>{if(conn&&conn.open)conn.send(m)};

let ang=0,pow=0,spin=0,drops=[],audio,lastSnd=0;
function snd(f,v){
  if(!audio||mode==='demo'||audio.currentTime-lastSnd<.02)return;
  const t=lastSnd=audio.currentTime,o=audio.createOscillator(),a=audio.createGain();
  o.frequency.value=f;a.gain.setValueAtTime(Math.min(v,.6)*.4,t);a.gain.exponentialRampToValueAtTime(.001,t+.07);
  o.connect(a).connect(audio.destination);o.start(t);o.stop(t+.08);
}
addEventListener('pointerdown',()=>{audio=audio||new AudioContext();audio.resume()});
function pos(e){
  const r=cv.getBoundingClientRect();
  return{x:(e.clientX-r.left)*880/r.width-M,y:(e.clientY-r.top)*480/r.height-M};
}
const aim=()=>({ux:Math.cos(ang),uy:Math.sin(ang),pow});
function share(force){
  if(!force&&Date.now()-lastSend<50)return;
  lastSend=Date.now();
  send({t:'aim',a:aim(),call:S.call,x:S.balls[0].x,y:S.balls[0].y});
}
function dragger(el,down,move,up){
  el.onpointerdown=e=>{if(!myTurn())return;el.setPointerCapture(e.pointerId);drag={id:el.id,y:e.clientY};down(e);if(drag)move(e)};
  el.onpointermove=e=>{if(drag&&drag.id===el.id&&myTurn()){move(e);share()}};
  el.onpointerup=()=>{if(drag&&drag.id===el.id){drag=null;up()}};
  el.onpointercancel=()=>{drag=null;pow=0};
}
function shoot(){
  const v=pow*(S.max||MAX);pow=0;
  if(v<.5||!myTurn())return share(true);
  if(needCall()&&S.call==null)return say('先に8番を落とすポケットをタップしてください');
  const vx=Math.cos(ang)*v,vy=Math.sin(ang)*v;
  if(mode==='practice')past.push(JSON.stringify(S));
  send({t:'shot',s:S,vx,vy,sp:spin});
  snd(900,v/20);fire(vx,vy,spin);
}
function behind(p){ /* 手球の後ろ方向の距離と、キューの軸からのずれ */
  const c=S.balls[0],dx=p.x-c.x,dy=p.y-c.y,ux=Math.cos(ang),uy=Math.sin(ang);
  return{along:-(dx*ux+dy*uy),off:Math.abs(dx*uy-dy*ux)};
}
let tapHole=-1;
dragger(cv,e=>{
  const p=pos(e),c=S.balls[0],q=behind(p);
  /* ポケット付近は、動かさずに離したら指定。ドラッグしたら通常の操作 */
  tapHole=needCall()?POCKETS.findIndex(h=>Math.hypot(p.x-h[0],p.y-h[1])<34):-1;
  drag.x0=e.clientX;
  drag.move=S.inHand&&Math.hypot(p.x-c.x,p.y-c.y)<28;
  drag.cue=!drag.move&&q.along>24&&q.along<360&&q.off<22;
  drag.start=q.along;
},e=>{
  if(tapHole>=0){
    if(Math.hypot(e.clientX-drag.x0,e.clientY-drag.y)<6)return;
    tapHole=-1;
  }
  const p=pos(e),c=S.balls[0];
  if(drag.cue){pow=Math.max(0,Math.min(1,(behind(p).along-drag.start)/150));return}
  if(!drag.move){ang=Math.atan2(p.y-c.y,p.x-c.x);return}
  const x=Math.max(R,Math.min(W-R,p.x)),y=Math.max(R,Math.min(H-R,p.y));
  if(S.balls.every(b=>b===c||b.out||Math.hypot(b.x-x,b.y-y)>2*R)){c.x=x;c.y=y}
},()=>{
  if(tapHole>=0){S.call=tapHole;shown='';share(true);return}
  pow?shoot():share(true);
});
dragger($('wheel'),()=>{},e=>{ang+=(e.clientY-drag.y)*.0015;$('wheel').style.backgroundPositionY=e.clientY+'px';drag.y=e.clientY},()=>share(true));
dragger($('power'),()=>{},e=>{pow=Math.max(0,Math.min(1,(e.clientY-drag.y)/$('power').clientHeight*1.2))},shoot);
/* マウスホイール/2本指スクロールで微調整 */
let scrolled=0;
$('stage').addEventListener('wheel',e=>{
  e.preventDefault();
  if(!myTurn()||drag)return;
  const d=(e.deltaY||e.deltaX)*(e.deltaMode?16:1);
  ang+=d*.00005;scrolled+=d;$('wheel').style.backgroundPositionY=scrolled/8+'px';share();
},{passive:false});
$('spin').onclick=()=>{spin=spin===0?1:spin===1?-1:0;$('spin').textContent=['引き球','回転なし','押し球'][spin+1]};
$('quit').onclick=()=>location.reload();

const needCall=()=>!!(S.callRule&&S.game===8&&mode!=='practice'&&S.group[S.turn]&&!left(S.group[S.turn]));
const fresh=(game,limit,callRule,tmode,max=MAX)=>Object.assign(newState(game),{limit,callRule,tmode,max,bank:[limit,limit],call:null,shots:0,look:{use:skin.use,frame:skin.frame,bg:skin.bg}});
let replay=null,history_=[],clock={id:'',end:0},prev=Date.now();
function endReplay(){
  if(!replay)return;
  clearTimeout(replay.timer);S=replay.s;replay=null;moving=false;shown='';drops=[];
}
function nextShot(){
  if(!replay)return;
  const h=history_[replay.i++];
  if(!h)return endReplay();
  replay.timer=0;S=JSON.parse(h.s);fire(h.vx,h.vy,h.sp);shown='';
}
$('watch').onclick=()=>{if(history_.length){replay={s:S,i:0};nextShot()}};
$('replayBtn').onclick=endReplay;
$('leave').onclick=()=>location.reload();
const mmss=t=>{t=Math.max(0,Math.ceil(t));return Math.floor(t/60)+':'+String(t%60).padStart(2,'0')};
function tick(){
  const now=Date.now(),dt=(now-prev)/1000;prev=now;
  if(replay&&!moving&&!replay.timer)replay.timer=setTimeout(nextShot,700);
  $('replayBtn').hidden=!replay;
  $('result').hidden=!(mode&&S.winner!==null&&!replay&&!moving);
  $('watch').hidden=!history_.length;
  const on=mode&&mode!=='practice'&&S.tmode&&S.tmode!=='none'&&S.winner===null&&!replay;
  if(!on){$('timer').textContent=replay?'リプレイ '+replay.i+' / '+history_.length:'';return}
  let rest;
  if(S.tmode==='total'){
    if(!moving)S.bank[S.turn]=Math.max(0,S.bank[S.turn]-dt);
    rest=S.bank[S.turn];
    $('timer').textContent=(mode==='cpu'?['あなた','CPU']:mode==='net'?(me?['相手','あなた']:['あなた','相手']):['P1','P2']).map((n,i)=>n+' '+mmss(S.bank[i])).join(' | ');
  }else{
    if(moving)return;
    const id=S.turn+':'+S.shots;
    if(clock.id!==id)clock={id,end:now+S.limit*1000};
    rest=(clock.end-now)/1000;
    $('timer').textContent='残り'+Math.max(0,Math.ceil(rest))+'秒';
  }
  const cpuOut=mode==='cpu'&&S.tmode==='total'&&S.turn===1&&!moving&&S.winner===null;
  if(rest<=0&&(myTurn()||cpuOut)){
    if(S.tmode==='total'){S.winner=1-S.turn;S.note='持ち時間切れ'}
    else{S.turn=1-S.turn;S.inHand=true;S.call=null;S.shots++;S.note='時間切れ!手球を自由に置けます'}
    drag=null;pow=0;send({t:'new',s:S});
  }
}
let money=0;
try{money=+localStorage.getItem('billiards-money')||0}catch(e){}
let stats={};
try{stats=JSON.parse(localStorage.getItem('billiards-stats'))||{}}catch(e){}
function showStats(){
  const row=(k,n)=>{const [w,l]=stats[k]||[0,0];return n+' '+w+'勝'+l+'敗'};
  $('record').textContent='戦績 / '+row('net','オンライン')+' / '+row('cpu0.05','CPU弱')+' / '+row('cpu0.018','CPU普通')+' / '+row('cpu0.003','CPU強');
}
function record(){
  if(replay||S.winner===null||S.rec||(mode!=='net'&&mode!=='cpu'))return;
  S.rec=true;
  const k=mode==='cpu'?'cpu'+cfg.level:'net';
  const won=S.winner===(mode==='cpu'?0:me);
  (stats[k]=stats[k]||[0,0])[won?0:1]++;
  if(won){
    try{money=+localStorage.getItem('billiards-money')||0}catch(e){} /* 別タブで増えた分も反映 */
    money+=10;
    try{localStorage.setItem('billiards-money',money)}catch(e){}
  }
  try{localStorage.setItem('billiards-stats',JSON.stringify(stats))}catch(e){}
}
showStats();
/* 通信対戦で打っている途中なら最後まで計算して、戦績と10$を確定する */
function settle(){
  if(mode!=='net'||replay||!moving)return;
  while(moving)step();
  record();
}
function receive(m){
  if(m.t==='cue'){peerCue=Object.hasOwn(CUES,m.id)?m.id:'q-classic';return}
  if(m.t!=='aim'){settle();endReplay()}
  if(m.t==='new'&&!m.s.shots&&m.s.winner===null)history_=[];
  else if(replay)return;
  if(m.t==='shot'){S=m.s;fire(m.vx,m.vy,m.sp)}
  else if(m.t==='new'){S=m.s;moving=false;drag=null;remoteAim=null}
  else if(m.t==='aim'&&!moving){remoteAim=m.a;S.call=m.call;S.balls[0].x=m.x;S.balls[0].y=m.y}
}
function say(t){$('status').textContent=$('msg').textContent=$('pmsg').textContent=t}
function setup(c){
  conn=c;
  c.on('open',()=>{
    send({t:'cue',id:skin.cue});
    mode='net';$('lobby').hidden=true;$('game').hidden=false;document.body.classList.add('playing');$('code').textContent='';
    if(me===0){S=fresh(cfg.game,cfg.limit,cfg.call,cfg.tmode,cfg.max);send({t:'new',s:S})}
  });
  c.on('data',receive);
  c.on('close',()=>{settle();mode=null;conn=null;say('相手との接続が切れました。ページを再読み込みしてください。')});
}
function start(isHost,code){
  if(!window.Peer)return say('通信ライブラリを読み込めません。ネット接続を確認してください。');
  if(peer)peer.destroy();
  conn=null;me=isHost?0:1;
  peer=isHost?new Peer('bld8ball-'+code):new Peer();
  say('接続しています…');
  peer.on('open',()=>{
    if(isHost){$('code').textContent=code;say('この合言葉を相手に伝えてください。相手の参加を待っています。')}
    else setup(peer.connect('bld8ball-'+code,{reliable:true}));
  });
  peer.on('connection',c=>{if(conn){c.close();return}setup(c)});
  peer.on('error',e=>{
    say(e.type==='unavailable-id'?'その合言葉は使用中です。別の合言葉にしてください。':e.type==='peer-unavailable'?'その合言葉の部屋がありません。確認してもう一度「参加」を押してください。':'接続できません('+e.type+')。もう一度お試しください。');
    if(mode!=='net'){peer.destroy();peer=null;conn=null;$('code').textContent=''}
  });
}
let cfg={mode:'net',game:8,level:.018},past=[],thinking=false;
const val=n=>document.querySelector('input[name='+n+']:checked').value;
function rows(){const t=val('tmode'),pr=cfg.mode==='practice';$('secRow').hidden=pr||t!=='shot';$('minRow').hidden=pr||t!=='total'}
document.querySelectorAll('input[name=tmode]').forEach(r=>r.onchange=rows);
function panel(open){$('panel').hidden=!open;$('pmsg').textContent=''}
for(const b of document.querySelectorAll('[data-m]'))b.onclick=()=>{
  cfg.mode=b.dataset.m;$('ptitle').textContent=b.querySelector('b').textContent;
  $('timeRow').hidden=$('callRow').hidden=cfg.mode==='practice';
  $('passRow').hidden=cfg.mode!=='net';$('levelRow').hidden=cfg.mode!=='cpu';
  $('pass').value=Math.random().toString(36).slice(2,6).padEnd(4,'X').toUpperCase();
  panel(true);rows();
};
$('tableTab').onclick=()=>openShelf('buy');
$('frameTab').onclick=()=>openShelf('frame');
$('bgTab').onclick=()=>openShelf('bg');
$('cueTab').onclick=()=>openShelf('cue');
$('wearTab').onclick=()=>openShelf('wear');
$('shopBtn').onclick=()=>{closeShelf();showPicks();$('shop').hidden=false;$('home').hidden=true;scrollTo(0,0)};
$('shopBack').onclick=()=>{$('shop').hidden=true;$('home').hidden=false;repaint();hero()};
$('back').onclick=()=>{if(peer)peer.destroy();peer=null;$('code').textContent='';say('');panel(false)};
$('go').onclick=()=>{
  cfg.game=+val('game');cfg.tmode=val('tmode');cfg.limit=cfg.tmode==='total'?+val('min'):+val('sec');cfg.call=!!val('call');cfg.level=+val('level');cfg.max=+val('cue');
  if(cfg.mode==='net'){
    const code=$('pass').value.trim().toUpperCase();
    if(Object.hasOwn(GIFTS,code))return say('その言葉は合言葉に使えません。別の合言葉にしてください。');
    return /^[A-Z0-9]{4,8}$/.test(code)?start(true,code):say('合言葉は英数字4〜8文字にしてください。');
  }
  if(peer)peer.destroy();
  mode=cfg.mode;me=0;S=fresh(cfg.game,cfg.limit,cfg.call,cfg.tmode,cfg.max);
  if(mode==='practice'){S.inHand=true;S.note='手球はドラッグで移動できます';$('undo').hidden=$('rack').hidden=false;$('p1').style.visibility='hidden'}
  $('game').hidden=false;document.body.classList.add('playing');
};
$('undo').onclick=()=>{if(!moving&&past.length){S=JSON.parse(past.pop());shown=''}};
$('rack').onclick=()=>{moving=false;past=[];const max=S.max;S=newState(S.game);S.max=max;S.inHand=true;shown=''};
/* CPU:狙える球とポケットの組を採点して打つ */
function clear(ax,ay,bx,by,skip){
  const ex=bx-ax,ey=by-ay,l=ex*ex+ey*ey||1;
  return S.balls.every(o=>{
    if(o.out||!o.n||skip===o)return true;
    const t=Math.max(0,Math.min(1,((o.x-ax)*ex+(o.y-ay)*ey)/l));
    return Math.hypot(o.x-ax-ex*t,o.y-ay-ey*t)>2*R-1;
  });
}
function plan(){
  const c=S.balls[0],targets=S.balls.filter(b=>b.n&&!b.out&&legal(b.n));
  let best=null;
  for(const b of targets)for(const [px,py] of POCKETS){
    const d2=Math.hypot(px-b.x,py-b.y),ux=(px-b.x)/d2,uy=(py-b.y)/d2,gx=b.x-ux*2*R,gy=b.y-uy*2*R;
    let cx=c.x,cy=c.y;
    if(S.inHand){
      cx=gx-ux*110;cy=gy-uy*110;
      if(cx<R||cx>W-R||cy<R||cy>H-R||S.balls.some(o=>o!==c&&!o.out&&Math.hypot(o.x-cx,o.y-cy)<2*R+1))continue;
    }
    const d1=Math.hypot(gx-cx,gy-cy)||1,cut=((gx-cx)*ux+(gy-cy)*uy)/d1;
    if(cut<.3||!clear(cx,cy,gx,gy,b)||!clear(b.x,b.y,px,py,b))continue;
    const score=cut*cut/(1+(d1+d2)/300);
    if(!best||score>best.score)best={score,pocket:POCKETS.findIndex(q=>q[0]===px&&q[1]===py),cx,cy,x:gx,y:gy,v:Math.min(17,6+(d1+d2/cut)/70)};
  }
  if(!best){const b=targets[0];best={cx:c.x,cy:c.y,x:b.x,y:b.y,v:11}}
  if(S.breaking)best={cx:c.x,cy:c.y,x:S.balls[1].x,y:S.balls[1].y+(Math.random()-.5)*16,v:S.max*(.88+Math.random()*.12)};
  return best;
}
function cpu(){
  if(thinking||replay||(mode!=='cpu'&&mode!=='demo')||(mode==='cpu'&&S.turn!==1)||moving||S.winner!==null)return;
  thinking=true;const state=S;
  setTimeout(()=>{
    if(S!==state||S.winner!==null){thinking=false;return}
    const q=plan(),c=S.balls[0],v=Math.min(q.v,S.max);c.x=q.cx;c.y=q.cy;if(needCall())S.call=q.pocket||0;
    const a=Math.atan2(q.y-c.y,q.x-c.x)+(Math.random()+Math.random()-1)*cfg.level*(S.breaking?.3:1.6);
    remoteAim={ux:Math.cos(a),uy:Math.sin(a),pow:v/S.max};
    setTimeout(()=>{thinking=false;if(S===state&&S.winner===null){snd(900,v/20);fire(Math.cos(a)*v,Math.sin(a)*v,0)}},900);
  },700);
}
/* 合言葉欄に入力すると、1回だけお金がもらえるコード(使用済みはブラウザに保存) */
const GIFTS={P2PSHOT:50,PEERSHOT:30};
let usedGifts={};
function redeem(code){
  try{Object.assign(usedGifts,JSON.parse(localStorage.getItem('billiards-gifts')))}catch(e){}
  $('join').value='';
  if(usedGifts[code])return say('このコードは使用済みです');
  usedGifts[code]=true;
  try{money=+localStorage.getItem('billiards-money')||0}catch(e){}
  money+=GIFTS[code];
  try{localStorage.setItem('billiards-money',money);localStorage.setItem('billiards-gifts',JSON.stringify(usedGifts))}catch(e){}
  say(GIFTS[code]+'$を入手しました(所持金 '+money+'$)');
}
$('joinBtn').onclick=()=>{
  const code=$('join').value.trim().toUpperCase();
  if(Object.hasOwn(GIFTS,code))return redeem(code);
  code.length>=4?start(false,code):say('4〜8文字の合言葉を入力してください。');
};
$('again').onclick=()=>{shown='';const lk=S.look;S=fresh(S.game,S.limit,S.callRule,S.tmode,S.max);if(lk)S.look=lk;history_=[];send({t:'new',s:S})};

function circle(x,y,r,f,c=g){c.fillStyle=f;c.beginPath();c.arc(x,y,r,0,7);c.fill()}
function poly(c,f,pts){c.fillStyle=f;c.beginPath();pts.forEach((p,i)=>i?c.lineTo(...p):c.moveTo(...p));c.fill()}
function line(a,b,c,d,col,w){g.strokeStyle=col;g.lineWidth=w;g.beginPath();g.moveTo(a,b);g.lineTo(c,d);g.stroke()}
cv.width=1760;cv.height=960;g.scale(2,2);
const table=document.createElement('canvas');table.width=1760;table.height=960;
/* 台のラシャの色。買った状態と使用中の色はブラウザに保存する */
const CLOTH={green:{felt:['#2fae68','#178a4c','#0a5530'],rail:['#063a20','#147a43','#35b06c'],edge:'#8ff0b866'},
  blue:{felt:['#3b8fd9','#1b66ae','#0b3a6b'],rail:['#06223f','#14559a','#3a8ad0'],edge:'#9fd0ff66'},
  emerald:{felt:['#0d6b52','#054636','#02231b'],rail:['#011a13','#06503c','#14806a'],edge:'#6fd8b855'},
  red:{felt:['#c8404a','#9c1f2b','#5a0b14'],rail:['#3a060c','#851824','#c04450'],edge:'#ffb0b866'}};
/* フレーム(木枠)。wood=地の色、grain=木目、line=飾り線、cap=角の金具、trim=ポケットの縁、dia=目印 */
const frame=(wood,grain,o={})=>({wood,grain,edge:'#ffd9a855',gap:'#150a04',trim:'#b8923f',hole:'#24130b',dia:'#f7ead0',...o});
const FRAMES={
  'f-classic':frame(['#a96a3e','#4a2210','#5c2d16','#2a1107'],['#1a080355','#e8a86a30']),
  'f-oak':frame(['#e0ac6a','#bd8245','#c99055','#9a6532'],['#6b3f1a44','#ffe0b040'],{cap:'#1c1c1e',trim:'#3a3a3d',dia:'#2a1a0c'}),
  'f-ebony':frame(['#2b2320','#120e0c','#1b1513','#060504'],['#00000077','#8a5a3a2e'],{edge:'#c9a45c44',trim:'#a8884a'}),
  'f-black':frame(['#2c2c30','#0d0d10','#17171a','#050506'],['#0000','#ffffff08'],{sharp:true,edge:'#ffffff14',gap:'#060607',trim:'#2e2e33',hole:'#0b0b0c',dia:'#55555c'}),
  'f-white':frame(['#ffffff','#e4e3df','#efeee9','#c9c8c3'],['#00000008','#ffffff33'],{sharp:true,line:'#141416',edge:'#fff',gap:'#0c0c0d',trim:'#1a1a1c',hole:'#0c0c0c',dia:'#161618'})
};
let skin={use:'green',frame:'f-classic',bg:'b-hall',cue:'q-classic'}; /* 買った色は skin.blue のように true になる */
try{skin=Object.assign(skin,JSON.parse(localStorage.getItem('billiards-skin')))}catch(e){}
/* キュー:先端から順に チップ・フェルール(fer)・シャフト(shaft)・ジョイント(joint)・フォアアーム(fore)・グリップ(wrap)・スリーブ(sleeve)・リング(ring)・バンパー。
   色は[暗,明,暗]の3色。inlay=ポイント(象嵌)の色、hatch=グリップの編み目の色。
   grain=木目、curl=杢(縞模様)、weave=カーボンの織り、brush=ヘアライン、diamonds=ひし形の象嵌。商品を増やすときは CUES と CUE_GOODS に足す */
const CUES={
  /* 標準:メイプルのシャフト、ワイン色のフォアアーム、黒いリネングリップ、真鍮のジョイント */
  'q-classic':{tip:'#6fb7e9',fer:['#b9b2a0','#fffdf4','#8a8372'],shaft:['#a8763a','#f4d79a','#946028'],joint:['#8b6a28','#ffe9a0','#6a4a12'],
    fore:['#3a0f18','#8a2c40','#2a0a10'],wrap:['#0d0b0a','#2a2523','#070605'],hatch:'#ffffff',sleeve:['#3a0f18','#8a2c40','#2a0a10'],ring:['#8b6a28','#ffe9a0','#6a4a12'],inlay:'#f0d9a0',grain:true},
  /* メイプル:杢の入った明るい木目、黒檀のポイント、茶色の革グリップ、ステンレスのジョイント */
  'q-maple':{tip:'#6fb7e9',fer:['#d8d2c0','#fffefa','#9a9484'],shaft:['#d9b878','#fff3d4','#b8904f'],joint:['#6f737a','#f4f6f8','#4a4e55'],
    fore:['#c79a5c','#f6dca0','#a97b3c'],wrap:['#5a3d22','#9a7044','#3e2813'],sleeve:['#c79a5c','#f6dca0','#a97b3c'],ring:['#4a2f16','#a8743a','#2e1a0a'],inlay:'#2a1a0e',grain:true,curl:true},
  /* カーボン:黒い光沢の軸に織り目、青いリングとチップ */
  'q-carbon':{tip:'#3b82f6',fer:['#8a8a92','#f4f4f6','#5a5a62'],shaft:['#0e0e11','#3c3c46','#09090b'],joint:['#6f737a','#f4f6f8','#4a4e55'],
    fore:['#101013','#3a3a44','#08080a'],wrap:['#141416','#34343a','#0a0a0c'],hatch:'#7aa7ff',sleeve:['#101013','#3a3a44','#08080a'],ring:['#2a5db0','#7fb0ff','#1a3f80'],weave:true},
  /* 白金:磨いたプラチナ色にヘアライン、白い革グリップ */
  'q-platinum':{tip:'#9fd0ff',fer:['#b9bec7','#ffffff','#8a8f99'],shaft:['#9aa0ab','#ffffff','#737984'],joint:['#c9cdd5','#ffffff','#7d828c'],
    fore:['#8f95a1','#fdfdff','#636874'],wrap:['#d9dbe0','#ffffff','#a3a7b0'],hatch:'#7d828c',sleeve:['#8f95a1','#fdfdff','#636874'],ring:['#6b707b','#e8ebf0','#4a4e57'],inlay:'#4a4e57',brush:true},
  /* 金のライン:黒檀に金のポイントとひし形、金のジョイントとリング */
  'q-gold':{tip:'#e8c77a',fer:['#9b7a1f','#ffe58a','#7a5a10'],shaft:['#0f0a07','#4a3a2c','#080504'],joint:['#9b7a1f','#ffe58a','#7a5a10'],
    fore:['#0f0a07','#4a3a2c','#080504'],wrap:['#0b0908','#27211d','#050403'],hatch:'#e8c77a',sleeve:['#0f0a07','#4a3a2c','#080504'],ring:['#9b7a1f','#ffe58a','#7a5a10'],inlay:'#e8c77a',diamonds:true,grain:true}
};
/* 自分のキューは自分の設定、相手のキューは相手から届いた設定で描く */
let peerCue='q-classic';
const cueFor=p=>mode==='net'?(p===me?skin.cue:peerCue):mode==='demo'||(mode==='cpu'&&p===1)?'q-classic':skin.cue;
/* 背景:c=[中心の色,外側の色]。商品を増やすときは BG と BG_GOODS に足す */
const BG={'b-hall':{c:['#27463a','#0d1110']},'b-navy':{c:['#24467a','#050a14']},'b-wine':{c:['#6a2433','#12060a']},'b-slate':{c:['#4a5059','#0b0d0f']},'b-neon':{c:['#6b2bb5','#0a0514']}};
const applyBg=id=>{const c=(BG[id]||BG['b-hall']).c;document.body.style.background='radial-gradient(circle at 50% 30%,'+c[0]+','+c[1]+' 75%) fixed'};
/* ショップ用:背景の上に、いま使っている台を小さく置いた絵 */
function paintBg(el,id){
  const t=el.getContext('2d'),w=el.width,h=el.height,c=BG[id].c;
  t.setTransform(1,0,0,1,0,0);
  const gr=t.createRadialGradient(w*.5,h*.3,0,w*.5,h*.3,Math.hypot(w*.5,h*.7)*.75);
  gr.addColorStop(0,c[0]);gr.addColorStop(1,c[1]);t.fillStyle=gr;t.fillRect(0,0,w,h);
  const tmp=document.createElement('canvas');tmp.width=1760;tmp.height=960;
  paintTable(tmp,CLOTH[skin.use]||CLOTH.green,FRAMES[skin.frame]||FRAMES['f-classic']);
  const tw=w*.55,th=tw*960/1760;
  t.shadowColor='#000b';t.shadowBlur=40;t.shadowOffsetY=16;
  t.drawImage(tmp,(w-tw)/2,(h-th)/2,tw,th);
}
function paintTable(target,cloth,fr){
  /* 木目とラシャの粒は、描くたびに変わらないよう固定の乱数で作る */
  let seed=20240611;const rnd=()=>{seed=(seed+0x6D2B79F5)|0;let k=Math.imul(seed^seed>>>15,1|seed);k=k+Math.imul(k^k>>>7,61|k)^k;return((k^k>>>14)>>>0)/4294967296};
  const t=target.getContext('2d');t.setTransform(2,0,0,2,0,0);t.clearRect(0,0,880,480);
  const grad=(f,stops)=>{stops.forEach((c,i)=>f.addColorStop(i/(stops.length-1),c));return f};
  const box=(x,y,w,h,r,f)=>{t.fillStyle=f;t.beginPath();t.roundRect(x,y,w,h,r);t.fill()};
  box(0,0,880,480,fr.sharp?0:14,grad(t.createLinearGradient(0,0,0,480),fr.wood));
  /* 木目 */
  t.save();t.beginPath();t.roundRect(0,0,880,480,fr.sharp?0:14);t.clip();
  for(let i=0;i<260;i++){
    const y=rnd()*480,x=rnd()*880;
    t.strokeStyle=fr.grain[i%2?0:1];t.lineWidth=rnd()*1.5+.3;
    t.beginPath();t.moveTo(x,y);t.bezierCurveTo(x+40,y-3,x+90,y+4,x+160,y);t.stroke();
  }
  if(fr.cap){t.fillStyle=fr.cap;for(const [x,y] of [[0,0],[824,0],[0,424],[824,424],[412,0],[412,456]])t.fillRect(x,y,56,x===412?24:56)}
  t.restore();
  if(fr.line){t.strokeStyle=fr.line;t.lineWidth=3;t.beginPath();t.roundRect(6,6,868,468,fr.sharp?0:10);t.stroke()}
  box(3,3,874,474,fr.sharp?0:12,'#0000');t.strokeStyle=fr.edge;t.lineWidth=2;t.stroke();
  t.translate(M,M);
  box(-17,-17,834,434,fr.sharp?0:8,fr.gap);
  box(-13,-13,826,426,4,grad(t.createRadialGradient(400,190,20,400,200,470),cloth.felt));
  /* ラシャの質感 */
  const n=document.createElement('canvas');n.width=n.height=128;
  const nc=n.getContext('2d');
  for(let i=0;i<5000;i++){nc.fillStyle=i%2?'#ffffff14':'#00000022';nc.fillRect(rnd()*128,rnd()*128,1,1)}
  t.fillStyle=t.createPattern(n,'repeat');t.fillRect(-13,-13,826,426);
  /* クッション(外側が暗く、縁が明るい) */
  const rail=(x0,y0,x1,y1,pts)=>{
    poly(t,grad(t.createLinearGradient(x0,y0,x1,y1),cloth.rail),pts);
    t.strokeStyle=cloth.edge;t.lineWidth=1;t.beginPath();t.moveTo(...pts[1]);t.lineTo(...pts[2]);t.stroke();
  };
  for(const x of [0,400]){
    rail(0,-13,0,0,[[x+20,-13],[x+34,0],[x+366,0],[x+380,-13]]);
    rail(0,413,0,400,[[x+20,413],[x+34,400],[x+366,400],[x+380,413]]);
  }
  rail(-13,0,0,0,[[-13,20],[0,34],[0,366],[-13,380]]);
  rail(813,0,800,0,[[813,20],[800,34],[800,366],[813,380]]);
  for(const [x,y,w,h,gx,gy] of [[0,0,800,14,0,1],[0,386,800,14,0,-1],[0,0,14,400,1,0],[786,0,14,400,-1,0]]){
    const x0=gx<0?x+w:x,y0=gy<0?y+h:y;
    t.fillStyle=grad(t.createLinearGradient(x0,y0,x0+gx*14,y0+gy*14),['#0007','#0000']);t.fillRect(x,y,w,h);
  }
  t.strokeStyle='#ffffff30';t.beginPath();t.moveTo(200,0);t.lineTo(200,400);t.stroke();
  circle(200,200,2.5,'#fff6',t);circle(580,200,2.5,'#fff6',t);
  const dia=(x,y)=>poly(t,fr.dia,[[x-5,y],[x,y-5],[x+5,y],[x,y+5]]);
  for(let i=1;i<8;i++)if(i!==4){dia(i*100,-28);dia(i*100,428)}
  for(let i=1;i<4;i++){dia(-28,i*100);dia(828,i*100)}
  for(const [x,y] of POCKETS){
    circle(x,y,23,fr.trim,t);
    circle(x,y,21,fr.hole,t);
    circle(x,y,19,grad(t.createRadialGradient(x,y+4,2,x,y,19),['#000','#050403','#1c130d']),t);
  }
  /* 照明 */
  box(-M,-M,880,480,fr.sharp?0:14,grad(t.createRadialGradient(400,170,60,400,200,540),['#fff6d81c','#0000','#0007']));
}
/* 販売をやめたダークウォールナットは、購入済みなら代金を返す */
if(skin['f-walnut']){
  delete skin['f-walnut'];money+=100;
  try{localStorage.setItem('billiards-money',money);localStorage.setItem('billiards-skin',JSON.stringify(skin))}catch(e){}
}
if(!FRAMES[skin.frame])skin.frame='f-classic';
if(!Object.hasOwn(BG,skin.bg))skin.bg='b-hall';
if(!Object.hasOwn(CUES,skin.cue))skin.cue='q-classic';
/* ネット対戦中は、部屋を作った人の台(S.look)を両方の画面に使う。相手から届いた値は存在するIDだけ受け入れる */
const curLook=()=>{
  const l=mode==='net'&&S&&S.look;
  return l&&Object.hasOwn(CLOTH,l.use)&&Object.hasOwn(FRAMES,l.frame)?{use:l.use,frame:l.frame,bg:Object.hasOwn(BG,l.bg)?l.bg:'b-hall'}:skin;
};
let lookKey='';
const repaint=()=>{
  const l=curLook(),fr=FRAMES[l.frame]||FRAMES['f-classic'];
  lookKey=l.use+'|'+l.frame+'|'+l.bg;
  applyBg(l.bg);
  paintTable(table,CLOTH[l.use]||CLOTH.green,fr);
  $('hero').style.borderRadius=fr.sharp?'0':'';
};
const syncLook=()=>{const l=curLook();if(l.use+'|'+l.frame+'|'+l.bg!==lookKey)repaint()};
repaint();
const isFrame=id=>id.startsWith('f-'),isBg=id=>id.startsWith('b-'),isCue=id=>id.startsWith('q-');
/* ショップ:「ボード」で買い、「コスチューム」で使う台を選ぶ。商品を増やすときは GOODS と CLOTH に足す */
const GOODS=[['blue','青いボード',50],['emerald','ダークエメラルドグリーンのボード',100],['red','赤いボード',150]];
const FRAME_GOODS=[['f-oak','ナチュラルオーク(黒い角金具)',30],['f-ebony','黒檀(エボニー)',40],['f-black','ブラック',100],['f-white','ホワイト×黒ライン',50]];
const BG_GOODS=[['b-navy','ネイビーラウンジ',20],['b-wine','ワインルーム',30],['b-slate','スレートグレー',40],['b-neon','ネオンパープル',60]];
const CUE_GOODS=[['q-maple','メイプル(木目)',30],['q-carbon','カーボン',50],['q-platinum','白金(プラチナ)',70],['q-gold','金のライン',100]];
/* ショップ用:暗い台の上に、大きくキューを置いた絵 */
function paintCue(el,id){
  const t=el.getContext('2d'),w=el.width,h=el.height;
  t.setTransform(1,0,0,1,0,0);
  const gr=t.createRadialGradient(w*.5,h*.4,0,w*.5,h*.4,w*.65);gr.addColorStop(0,'#2b3a35');gr.addColorStop(1,'#0b0f0e');
  t.fillStyle=gr;t.fillRect(0,0,w,h);
  t.setTransform(4.6,0,0,4.6,0,0);
  stick(364,112,Math.cos(.05),Math.sin(.05),2,id,t);
}
const slideCache={};
function slide(id){
  let el=slideCache[id];
  if(!el){
    el=slideCache[id]=document.createElement('canvas');el.className='slide';el.width=1760;el.height=960;if(isBg(id))paintBg(el,id);
    else if(isCue(id))paintCue(el,id);
    else{paintTable(el,CLOTH[isFrame(id)?skin.use:id],FRAMES[isFrame(id)?id:skin.frame]);
    el.style.borderRadius=FRAMES[isFrame(id)?id:skin.frame].sharp?'0':''}
    el.onclick=()=>{if(!dragMoved)turnTo(Math.round(turn)+wrap(items.findIndex(g=>g[0]===id)-Math.round(turn)))};
  }
  return el;
}
let tab='buy',items=[],turn=0,anim=0,grab=null,dragMoved=false,wheelAt=0;
const wrap=d=>{const n=items.length;d=((d%n)+n)%n;return d>n/2?d-n:d};
const current=()=>items[((Math.round(turn)%items.length)+items.length)%items.length];
/* 商品を奥行きのある輪に並べる。正面が選択中 */
function renderShelf(){
  const rx=$('ring').clientWidth*.78,step=2*Math.PI/Math.max(items.length,3);
  items.forEach(([id],k)=>{
    const t=wrap(k-turn)*step,c=(Math.cos(t)+1)/2,el=slide(id);
    el.style.transform='translate3d('+Math.sin(t)*rx+'px,0,'+(Math.cos(t)-1)*190+'px) rotateY('+(-Math.sin(t)*34)+'deg) scale('+(.6+.4*c)+')';
    el.style.opacity=.18+.82*Math.pow(c,.7);el.style.zIndex=Math.round(c*100);
    el.style.filter=c>.97?'none':'brightness('+(.55+.45*c)+')';
  });
  showItem();
}
function showItem(){
  $('money').textContent='所持金:'+money+'$';
  if($('shelf').hidden)return;
  const [id,name,price]=current(),b=$('itemBtn');
  $('itemName').textContent=name;
  if(tab!=='wear'){
    b.textContent=skin[id]?'購入済み':price+'$で購入';b.disabled=!!skin[id]||money<price;
    $('itemNote').textContent=skin[id]?'「コスチューム」で使えます':money<price?'あと'+(price-money)+'$必要です':'';
  }else{
    const used=(isFrame(id)?skin.frame:skin.use)===id;
    b.textContent=used?'使用中':isFrame(id)?'このフレームを使う':'このボードを使う';b.disabled=used;
    $('itemNote').textContent=isFrame(id)?'フレーム':'ボード';
  }
}
function turnTo(target){
  cancelAnimationFrame(anim);
  const from=turn,t0=performance.now();
  const go=now=>{
    const p=Math.max(0,Math.min(1,(now-t0)/650));
    turn=from+(target-from)*(1-Math.pow(1-p,3));renderShelf();
    if(p<1)anim=requestAnimationFrame(go);
  };
  anim=requestAnimationFrame(go);
}
const turnBy=d=>{if(items.length>1)turnTo(Math.round(turn)+d)};
const BOARD_LIST=[['green','緑のボード'],...GOODS],FRAME_LIST=[['f-classic','クラシック木枠'],...FRAME_GOODS];
const BG_LIST=[['b-hall','ホール(標準)'],...BG_GOODS];
const CUE_LIST=[['q-classic','標準のキュー'],...CUE_GOODS];
const owned=id=>id==='green'||id==='f-classic'||id==='b-hall'||id==='q-classic'||!!skin[id];
let tryOn={},part=null; /* part: 開いている項目。null は項目の一覧 */
const saveSkin=()=>{try{localStorage.setItem('billiards-skin',JSON.stringify(skin))}catch(e){}};
const SHORT={green:'グリーン',blue:'ブルー',emerald:'エメラルド',red:'レッド','f-classic':'クラシック','f-oak':'オーク','f-ebony':'黒檀','f-black':'ブラック','f-white':'ホワイト','b-hall':'ホール','b-navy':'ネイビー','b-wine':'ワイン','b-slate':'スレート','b-neon':'ネオン','q-classic':'標準','q-maple':'メイプル','q-carbon':'カーボン','q-platinum':'白金','q-gold':'金ライン'};
const PARTS={use:['ボード',BOARD_LIST],frame:['フレーム',FRAME_LIST],bg:['背景',BG_LIST],cue:['キュー',CUE_LIST]};
const colorOf=(key,id)=>key==='cue'?CUES[id].shaft[1]:key==='bg'?BG[id].c[0]:key==='use'?CLOTH[id].felt[1]:FRAMES[id].wood[id==='f-white'?0:1];
function row(key,id,label,value,on,click){
  const b=document.createElement('button');
  b.className='row'+(on?' on':'');
  b.innerHTML='<i></i><span></span><small></small>';
  b.children[0].style.background=colorOf(key,id);
  b.children[1].textContent=label;b.children[2].textContent=value;
  b.onclick=click;
  return b;
}
function dress(){
  const pv=$('preview'),fr=FRAMES[tryOn.frame];
  paintTable(pv,CLOTH[tryOn.use],fr);pv.style.borderRadius=fr.sharp?'0':'';applyBg(tryOn.bg);
  if(part==='cue'){const t=pv.getContext('2d'),a=.06;circle(430,200,11,'#f8f5ea',t);stick(430,200,Math.cos(a),Math.sin(a),16,tryOn.cue,t)} /* キューは「キュー」を選んでいる間だけ見せる */
  $('look').textContent=SHORT[tryOn.use]+' / '+SHORT[tryOn.frame]+' / '+SHORT[tryOn.bg]+' / '+SHORT[tryOn.cue]+'キュー';
  $('trying').hidden=owned(tryOn.use)&&owned(tryOn.frame)&&owned(tryOn.bg)&&owned(tryOn.cue);
  $('atitle').textContent=part?'‹ '+PARTS[part][0]:'カスタマイズ';
  $('atitle').className=part?'back':'';
  $('rows').replaceChildren(...(part
    ?PARTS[part][1].map(([id])=>{
      const on=tryOn[part]===id;
      return row(part,id,SHORT[id],!owned(id)?'未入手':on?'✓':'',on,()=>{tryOn[part]=id;if(owned(id)){skin[part]=id;saveSkin();repaint()}dress()});
    })
    :Object.entries(PARTS).map(([key,[name]])=>row(key,tryOn[key],name,SHORT[tryOn[key]]+'  ›',false,()=>{part=key;dress()}))));
  $('toShop').hidden=!part||owned(tryOn[part]);
  $('money').textContent='';
}
$('atitle').onclick=()=>{if(part){part=null;dress()}};
/* 未入手の色はショップの同じ商品へ移動する */
$('toShop').onclick=()=>{
  const id=tryOn[part];
  openShelf(part==='use'?'buy':part==='frame'?'frame':part==='bg'?'bg':'cue');
  turn=items.findIndex(g=>g[0]===id);renderShelf();
};
/* ショップを開いた直後の画面:全商品からランダムに6つ並べる。押すとその商品の棚へ移動する */
function showPicks(){
  const all=[['buy',GOODS],['frame',FRAME_GOODS],['bg',BG_GOODS],['cue',CUE_GOODS]].flatMap(([t,list])=>list.map(g=>[t,...g]));
  $('picks').replaceChildren(...shuffle(all).slice(0,6).map(([t,id,name,price])=>{
    const b=document.createElement('button'),el=document.createElement('canvas'),n=document.createElement('b'),p=document.createElement('small');
    b.className='pick';el.width=1760;el.height=960;
    if(isBg(id))paintBg(el,id);
    else if(isCue(id))paintCue(el,id);
    else{
      const fr=FRAMES[isFrame(id)?id:skin.frame];
      paintTable(el,CLOTH[isFrame(id)?skin.use:id],fr);el.style.borderRadius=fr.sharp?'0':'';
    }
    n.textContent=name;p.textContent=skin[id]?'購入済み':price+'$';
    b.append(el,n,p);
    b.onclick=()=>{openShelf(t);turn=items.findIndex(g=>g[0]===id);renderShelf()};
    return b;
  }));
  $('picks').hidden=false;
}
function openShelf(name){
  $('picks').hidden=true;
  cancelAnimationFrame(anim);tab=name;applyBg(skin.bg);
  for(const k in slideCache)delete slideCache[k]; /* 組み合わせが変わるので描き直す */
  items=tab==='buy'?GOODS:tab==='frame'?FRAME_GOODS:tab==='bg'?BG_GOODS:tab==='cue'?CUE_GOODS:[['green','緑のボード'],...GOODS.filter(g=>skin[g[0]]),['f-classic','クラシック木枠'],...FRAME_GOODS.filter(g=>skin[g[0]])];
  turn=tab==='wear'?Math.max(0,items.findIndex(g=>g[0]===skin.use)):0;
  $('dress').hidden=name!=='wear';
  for(const [t,v] of [['tableTab','buy'],['frameTab','frame'],['bgTab','bg'],['cueTab','cue'],['wearTab','wear']])$(t).classList.toggle('on',v===tab);
  if(name==='wear'){$('shelf').hidden=true;tryOn={use:skin.use,frame:skin.frame,bg:skin.bg,cue:skin.cue};part=null;return dress()}
  $('ring').replaceChildren(...items.map(g=>slide(g[0])));
  $('shelf').hidden=false;$('prev').hidden=$('next').hidden=items.length<2;
  for(const [t,v] of [['tableTab','buy'],['frameTab','frame'],['bgTab','bg'],['cueTab','cue'],['wearTab','wear']])$(t).classList.toggle('on',v===tab);
  renderShelf();
}
function closeShelf(){
  cancelAnimationFrame(anim);$('shelf').hidden=true;$('dress').hidden=true;
  for(const t of ['tableTab','frameTab','bgTab','cueTab','wearTab'])$(t).classList.remove('on');
  showItem();
}
$('itemBtn').onclick=()=>{
  const [id,,price]=current();
  if(tab!=='wear'){
    if(skin[id]||money<price)return;
    money-=price;skin[id]=true;
    try{localStorage.setItem('billiards-money',money)}catch(e){}
  }else{skin[isFrame(id)?'frame':'use']=id;repaint()}
  try{localStorage.setItem('billiards-skin',JSON.stringify(skin))}catch(e){}
  showItem();
};
$('prev').onclick=()=>turnBy(-1);$('next').onclick=()=>turnBy(1);
$('car').addEventListener('keydown',e=>{if(e.key==='ArrowRight'){e.preventDefault();turnBy(1)}if(e.key==='ArrowLeft'){e.preventDefault();turnBy(-1)}});
$('car').addEventListener('wheel',e=>{
  e.preventDefault();
  if(Date.now()-wheelAt>350){wheelAt=Date.now();turnBy(Math.sign(e.deltaY||e.deltaX))}
},{passive:false});
$('car').addEventListener('pointerdown',e=>{
  if(e.target.closest('button')||(e.pointerType==='mouse'&&e.button!==0))return;
  cancelAnimationFrame(anim);dragMoved=false;grab={x:e.clientX,turn,base:Math.round(turn),id:e.pointerId};
});
addEventListener('pointermove',e=>{
  if(!grab||e.pointerId!==grab.id||items.length<2)return;
  const dx=e.clientX-grab.x;
  if(Math.abs(dx)>6)dragMoved=true;
  if(dragMoved){turn=grab.turn-dx/($('ring').clientWidth*.6);renderShelf()}
});
function release(e){
  if(!grab||e.pointerId!==grab.id)return;
  const d=grab,dx=e.clientX-d.x;grab=null;
  let target=Math.round(turn);
  if(dragMoved&&target===d.base&&Math.abs(dx)>30)target+=dx<0?1:-1;
  if(dragMoved||turn!==target)turnTo(target);
}
addEventListener('pointerup',release);addEventListener('pointercancel',release);
addEventListener('resize',()=>{if(!$('shop').hidden&&!$('shelf').hidden)renderShelf()});
/* 球は1画素ずつ陰影をつけ、転がった向きを保持する */
const looks={},SZ=96;
function look(x,y,n){
  let o=looks[n];
  if(!o){o=looks[n]={u:[1,0,0],v:[0,1,0],w:[0,0,1],x,y,c:document.createElement('canvas'),dirty:true};o.c.width=o.c.height=SZ}
  const dx=x-o.x,dy=y-o.y,d=Math.hypot(dx,dy);
  o.x=x;o.y=y;
  if(d>.01&&d<40){
    const kx=-dy/d,ky=dx/d,cs=Math.cos(d/R),sn=Math.sin(d/R);
    for(const a of [o.u,o.v,o.w]){
      const [p,q,r]=a,m=(kx*p+ky*q)*(1-cs);
      a[0]=p*cs+ky*r*sn+kx*m;a[1]=q*cs-kx*r*sn+ky*m;a[2]=r*cs+(kx*q-ky*p)*sn;
    }
    o.dirty=true;
  }
  if(o.dirty){paint(o,n);o.dirty=false}
  return o;
}
function paint(o,n){
  const c=o.c.getContext('2d'),img=c.createImageData(SZ,SZ),px=img.data;
  const hex=parseInt(COLORS[n>8?n-8:n].slice(1),16),base=[hex>>16,hex>>8&255,hex&255],white=[246,242,230];
  const {v,w}=o,h=SZ/2;
  for(let j=0;j<SZ;j++)for(let i=0;i<SZ;i++){
    const x=(i+.5-h)/h,y=(j+.5-h)/h,rr=x*x+y*y;
    if(rr>1)continue;
    const z=Math.sqrt(1-rr);
    let col=base;
    if(n>8&&Math.abs(x*v[0]+y*v[1]+z*v[2])>.55)col=white;
    if(n&&Math.abs(x*w[0]+y*w[1]+z*w[2])>.87)col=white;
    const light=.34+.74*Math.max(0,-.4*x-.55*y+.73*z);
    const h2=Math.max(0,-.22*x-.31*y+.925*z),spec=Math.pow(h2,28)*55+Math.pow(h2,260)*210;
    const k=(j*SZ+i)*4;
    for(let q=0;q<3;q++)px[k+q]=col[q]*light+spec;
    px[k+3]=Math.min(1,(1-Math.sqrt(rr))*h)*255;
  }
  c.putImageData(img,0,0);
}
function ball(x,y,n,r=R){
  const o=look(x,y,n);
  g.drawImage(o.c,x-r,y-r,2*r,2*r);
  if(!n)return;
  const s=o.w[2]<0?-1:1,w=o.w,u=o.u,v=o.v;
  g.save();g.translate(x+s*w[0]*r,y+s*w[1]*r);
  g.transform(s*u[0],s*u[1],v[0],v[1],0,0);
  g.fillStyle='#111';g.font='900 '+r*.62+'px sans-serif';g.textAlign='center';g.textBaseline='middle';g.fillText(n,0,.4);
  g.restore();
}
let fx=[],strike=null;
function spark(x,y,count,col,speed){
  for(let i=0;i<count;i++){const a=Math.random()*7,v=Math.random()*speed;fx.push({x,y,vx:Math.cos(a)*v,vy:Math.sin(a)*v,t:1,col})}
}
/* キューの太さ(先端からの距離, 半径)。この点の間は直線でつなぐ */
const KN=[[0,2.6],[5,2.6],[16,3],[206,4.4],[207,4.8],[214,4.8],[215,5],[262,5.5],[312,5.9],[338,6.4],[344,6.4]];
const BUMP=['#050505','#2e2e2e','#000'];
function stick(x,y,ux,uy,back,id='q-classic',c=g){
  const q=CUES[id]||CUES['q-classic'];
  const P=(d,w)=>[x-ux*(back+d)-uy*w,y-uy*(back+d)+ux*w];
  const hw=d=>{for(let i=1;i<KN.length;i++)if(d<=KN[i][0]){const[a,b]=KN[i-1],[e,f]=KN[i];return e===a?f:b+(f-b)*(d-a)/(e-a)}return KN[KN.length-1][1]};
  const path=pts=>{c.beginPath();pts.forEach((p,i)=>i?c.lineTo(...p):c.moveTo(...p))};
  const line=(pts,col,w)=>{path(pts);c.strokeStyle=col;c.lineWidth=w;c.stroke()};
  const seg=(d,e,fill)=>{const ds=[d,...KN.map(k=>k[0]).filter(v=>v>d&&v<e),e];path([...ds.map(v=>P(v,-hw(v))),...ds.reverse().map(v=>P(v,hw(v)))]);c.fillStyle=fill;c.fill()};
  const mat=(d,e,k)=>{const W=Math.max(hw(d),hw(e))+.3,f=c.createLinearGradient(...P(d,-W),...P(d,W));f.addColorStop(0,k[0]);f.addColorStop(.35,k[1]);f.addColorStop(1,k[2]);seg(d,e,f)};
  const edge=f=>KN.map(([d])=>P(d,f*hw(d)));
  const bias=(d,e,step,sw,col,w)=>{c.beginPath();for(let v=d;v<e;v+=step){const n=Math.min(e,v+step*1.6);c.moveTo(...P(v,-sw*hw(v)));c.lineTo(...P(n,sw*hw(n)))}c.strokeStyle=col;c.lineWidth=w;c.stroke()};
  c.save();c.lineCap='round';c.lineJoin='round';
  c.save();c.translate(5,9);seg(4,338,'#0003');c.restore();
  /* 本体 */
  mat(0,5,['#6b4a2b','#b08a5c','#4e341c']);
  c.fillStyle=q.tip;c.beginPath();c.ellipse(...P(.8,0),1.5,2.1,Math.atan2(uy,ux)+Math.PI/2,0,7);c.fill(); /* チップのチョーク */
  mat(5,16,q.fer);mat(16,206,q.shaft);mat(206,214,q.joint);mat(214,262,q.fore);mat(262,312,q.wrap);mat(312,338,q.sleeve);mat(338,344,BUMP);
  for(const d of [262,312,338])mat(d-1.3,d+1.3,q.ring);
  /* 木目・杢・織り・ヘアライン(毎フレーム同じ形になる固定の模様) */
  if(q.grain){
    for(let i=0;i<9;i++){const f=(i*.618%1)*1.7-.85;line([20,70,120,170,204].map(d=>P(d,f*hw(d)+Math.sin(i*2.7+d/37)*.5)),'rgba(70,35,5,.22)',.6)}
    for(let i=0;i<4;i++){const f=(i*.618%1)*1.6-.8;line([216,240,260].map(d=>P(d,f*hw(d)+Math.sin(i*3.1+d/20)*.4)),'rgba(255,255,255,.12)',.5)}
  }
  if(q.curl){bias(22,204,8,1,'rgba(120,70,20,.16)',2.2);bias(216,260,6,1,'rgba(110,60,15,.28)',2.4);bias(314,336,6,1,'rgba(110,60,15,.28)',2.4)}
  if(q.weave)for(const [d,e] of [[214,262],[312,338]]){bias(d,e,2.6,1,'rgba(255,255,255,.14)',.8);bias(d,e,2.6,-1,'rgba(0,0,0,.4)',.8)}
  if(q.brush)for(let i=0;i<16;i++){const f=(i*.381+.07)%1*1.8-.9;line(KN.filter(k=>k[0]>=16&&k[0]<=338).map(([d])=>P(d,f*hw(d))),i%2?'rgba(255,255,255,.22)':'rgba(0,0,0,.1)',.5)}
  if(q.hatch){c.globalAlpha=.3;bias(264,311,2.6,1,q.hatch,.7);bias(264,311,2.6,-1,q.hatch,.7);c.globalAlpha=1}
  /* ポイント(象嵌)とひし形 */
  if(q.inlay){
    c.fillStyle=q.inlay;
    for(const t of [[[262,-3.4],[262,3.4],[226,0]],[[262,-5.5],[262,-2.6],[244,-4.2]],[[262,5.5],[262,2.6],[244,4.2]]]){path(t.map(([d,w])=>P(d,w)));c.fill()}
  }
  if(q.diamonds){c.fillStyle=q.inlay;path([[314,0],[325,-3.8],[336,0],[325,3.8]].map(([d,w])=>P(d,w)));c.fill()}
  /* 境目の線と、円筒の艶(ハイライトと縁の影) */
  for(const d of [5,16,206,214,262,312,338])line([P(d,-hw(d)),P(d,hw(d))],'rgba(0,0,0,.45)',.8);
  line(edge(-1),'rgba(0,0,0,.38)',.8);line(edge(1),'rgba(0,0,0,.5)',.9);
  line(edge(-.42).slice(2),'rgba(255,255,255,.34)',1.1);line(edge(.55).slice(2),'rgba(255,255,255,.1)',.8);
  c.restore();
}
function effects(){
  if(strike){stick(strike.x,strike.y,strike.ux,strike.uy,Math.max(2,strike.t*30-14),strike.cue);if((strike.t-=.08)<=0)strike=null}
  fx=fx.filter(f=>f.t>0);
  for(const f of fx){
    g.globalAlpha=Math.max(0,f.t);
    if(f.ring){g.strokeStyle=f.col;g.lineWidth=3*f.t;g.beginPath();g.arc(f.x,f.y,10+(1-f.t)*34,0,7);g.stroke()}
    else{circle(f.x,f.y,1+f.t*1.5,f.col);f.x+=f.vx;f.y+=f.vy}
    f.t-=.035;
  }
  g.globalAlpha=1;
  if(mode&&S.winner!==null&&Math.random()<.3)spark(Math.random()*W,Math.random()*H,14,['#ffd45c','#ff6b7a','#7fd4ff','#fff'][Math.random()*4|0],3);
}
function guide(c,a){
  const {ux,uy}=a;
  let t=Math.min(ux>0?(W-R-c.x)/ux:ux<0?(R-c.x)/ux:1e4,uy>0?(H-R-c.y)/uy:uy<0?(R-c.y)/uy:1e4),hit=null;
  for(const b of S.balls){
    if(b===c||b.out)continue;
    const dx=b.x-c.x,dy=b.y-c.y,along=dx*ux+dy*uy,off=dx*uy-dy*ux,h=4*R*R-off*off;
    if(along>0&&h>0&&along-Math.sqrt(h)<t){t=along-Math.sqrt(h);hit=b}
  }
  const x=c.x+ux*t,y=c.y+uy*t;
  line(c.x,c.y,x,y,'#fffc',1.5);
  g.beginPath();g.arc(x,y,R,0,7);g.stroke();
  if(hit&&mode!=='practice'&&!legal(hit.n)){
    g.strokeStyle='#ff4d4d';g.lineWidth=2.5;g.beginPath();g.arc(x,y,R,0,7);g.stroke();
    line(x-R*.7,y-R*.7,x+R*.7,y+R*.7,'#ff4d4d',2.5);
  }else if(hit)line(hit.x,hit.y,hit.x+(hit.x-x)*2.5,hit.y+(hit.y-y)*2.5,'#ffd978',2);
  stick(c.x,c.y,ux,uy,16+a.pow*90,cueFor(S.turn));
}
function draw(){
  g.drawImage(table,0,0,880,480);
  g.save();g.translate(M,M);
  for(const b of S.balls)if(!b.out){{const x=b.x+(b.x-400)*.016+2,y=b.y+(b.y-200)*.02+4,sh=g.createRadialGradient(x,y,3,x,y,R+7);
    sh.addColorStop(0,'#000b');sh.addColorStop(1,'#0000');circle(x,y,R+7,sh);}ball(b.x,b.y,b.n)}
  for(const b of S.balls){
    const v=Math.hypot(b.vx,b.vy);
    if(!b.out&&moving&&v>4){const f=g.createLinearGradient(b.x,b.y,b.x-b.vx*4,b.y-b.vy*4);f.addColorStop(0,'#fff5');f.addColorStop(1,'#fff0');line(b.x,b.y,b.x-b.vx*4,b.y-b.vy*4,f,R*1.4)}
  }
  for(const b of S.balls)if(!b.out&&moving&&Math.hypot(b.vx,b.vy)>4)ball(b.x,b.y,b.n);
  drops=drops.filter(d=>d.t>0);
  for(const d of drops){ball(d.x,d.y,d.n,R*d.t);d.t-=.07}
  if(!remoteAim)eased=null;
  else if(!eased)eased={...remoteAim};
  else for(const k of ['ux','uy','pow'])eased[k]+=(remoteAim[k]-eased[k])*.3;
  if(eased){const l=Math.hypot(eased.ux,eased.uy)||1;eased.ux/=l;eased.uy/=l}
  const a=myTurn()?aim():eased,c=S.balls[0];
  if(a&&!moving&&!c.out&&S.winner===null)guide(c,a);
  if(S.inHand&&myTurn()){g.setLineDash([4,4]);g.strokeStyle='#fff';g.beginPath();g.arc(c.x,c.y,R+7,0,7);g.stroke();g.setLineDash([])}
  if(needCall()&&!moving&&S.winner===null)POCKETS.forEach(([x,y],i)=>{
    if(S.call!=null&&S.call!==i)return;
    g.strokeStyle='#ffd45c';g.lineWidth=S.call===i?4:2;g.beginPath();g.arc(x,y,24+(S.call===i?0:Math.sin(performance.now()/200)*3),0,7);g.stroke();
  });
  effects();
  g.restore();
  $('fill').style.height=pow*100+'%';
}
let shown='',eased=null;
function hud(){
  if(!mode||mode==='demo')return;
  const name=i=>mode==='cpu'?(i?'CPU':'あなた'):mode==='practice'?'練習モード':mode==='local'?'プレイヤー'+(i+1):i===me?'あなた':'相手';
  const key=mode+S.turn+S.winner+S.group+S.note+S.balls.map(b=>+b.out).join('');
  if(key===shown)return;
  shown=key;
  for(const i of [0,1]){
    const card=$('p'+i),t=S.group[i];
    card.classList.toggle('on',S.turn===i&&S.winner===null);
    card.querySelector('.slots').hidden=S.game===9;
    card.querySelector('b').textContent=name(i)+(S.game===9||mode==='practice'?'':(t?(left(t)?(t==='solid'?' / ソリッド':' / ストライプ'):' / 8番を狙う'):' / 未定'));
    card.querySelector('.slots').innerHTML=[1,2,3,4,5,6,7].map(k=>{
      const n=t==='stripe'?k+8:k;
      if(!t||!S.balls.find(b=>b.n===n).out)return'<i></i>';
      const col=COLORS[k];
      return'<i style="background:'+(n>8?'linear-gradient(#fff 22%,'+col+' 22% 78%,#fff 78%)':col)+'"><span style="background:#fff;border-radius:50%;padding:0 .2cqw">'+n+'</span></i>';
    }).join('');
  }
  $('winner').textContent=S.winner===null?'':name(S.winner)+'の勝ち'+((mode==='cpu'&&S.winner===0)||(mode==='net'&&S.winner===me)?'(+10$)':'');
  say(S.winner!==null?name(S.winner)+'の勝ち!':(mode==='practice'?'':name(S.turn)+'の番 — ')+S.note+(S.game===9&&mode!=='practice'?' / 次は'+lowest()+'番':''));
}
let last=performance.now(),acc=0;
function loop(now){
  acc+=Math.min(now-last,100);last=now;
  while(acc>=1000/960){
    if(moving)step();
    acc-=1000/960;
  }
  syncLook();cpu();draw();hud();tick();record();demoTick();if(mode==='demo')heroCopy();
  requestAnimationFrame(loop);
}
S=newState();
function sprite(n){
  const c=document.createElement('canvas');c.width=c.height=SZ;
  paint({u:[1,0,0],v:[0,1,0],w:[0,0,1],c},n);
  if(n){const t=c.getContext('2d');t.fillStyle='#111';t.font='900 30px sans-serif';t.textAlign='center';t.textBaseline='middle';t.fillText(n,SZ/2,SZ/2+2)}
  return c;
}
document.querySelectorAll('.item i').forEach((el,i)=>el.style.background='url('+sprite(i+1).toDataURL()+') center/100% no-repeat');
const heroBalls=newState().balls.map(b=>({x:b.x,y:b.y,img:sprite(b.n)}));
function hero(){
  const h=$('hero'),dpr=Math.max(2,devicePixelRatio||1),w=Math.round(h.clientWidth*dpr);
  if(!w)return;
  h.width=w;h.height=Math.round(w*480/880);
  const t=h.getContext('2d');
  t.scale(w/880,w/880);t.imageSmoothingQuality='high';
  t.drawImage(table,0,0,880,480);
  t.translate(M,M);
  const cue=heroBalls[0],ang=Math.atan2(heroBalls[1].y-cue.y,heroBalls[1].x-cue.x),ux=Math.cos(ang),uy=Math.sin(ang);
  /* 狙い線 */
  t.setLineDash([6,7]);t.strokeStyle='#ffffff88';t.lineWidth=1.5;
  t.beginPath();t.moveTo(cue.x+ux*R,cue.y+uy*R);t.lineTo(heroBalls[1].x-ux*2*R,heroBalls[1].y-uy*2*R);t.stroke();t.setLineDash([]);
  /* 球と影 */
  for(const b of heroBalls){
    const s=t.createRadialGradient(b.x+2,b.y+4,3,b.x+2,b.y+4,R+7);
    s.addColorStop(0,'#000b');s.addColorStop(1,'#0000');
    t.fillStyle=s;t.beginPath();t.arc(b.x+2,b.y+4,R+7,0,7);t.fill();
    t.drawImage(b.img,b.x-R,b.y-R,2*R,2*R);
  }
  /* キュー(自分の設定) */
  stick(cue.x,cue.y,ux,uy,14,skin.cue,t);
}
hero();addEventListener('resize',hero);
/* ホームで少し待つとCPU同士のデモ対戦をヒーロー枠に映す */
let idleAt=Date.now()+4000,endAt=0;
function heroCopy(){const h=$('hero'),t=h.getContext('2d');t.setTransform(1,0,0,1,0,0);t.drawImage(cv,0,0,h.width,h.height)}
function startDemo(){
  mode='demo';me=0;S=fresh(Math.random()<.5?8:9,30,false,'none');
  history_=[];shown='';drops=[];fx=[];strike=null;remoteAim=null;moving=false;
}
function stopDemo(){
  mode=null;moving=false;S=newState();remoteAim=null;eased=null;drops=[];fx=[];strike=null;history_=[];shown='';endAt=0;
  idleAt=Date.now()+8000;hero();
}
function demoTick(){
  const now=Date.now();
  if(mode==='demo'){
    if(S.winner!==null&&!moving){endAt=endAt||now+3500;if(now>endAt){endAt=0;startDemo()}}
    return;
  }
  if(mode||peer||!$('panel').hidden||!$('shop').hidden||document.body.classList.contains('playing')||document.hidden){idleAt=now+4000;return}
  if(now>idleAt)startDemo();
}
addEventListener('pointerdown',()=>{if(mode==='demo')stopDemo()},true);
addEventListener('keydown',()=>{if(mode==='demo')stopDemo()},true);
requestAnimationFrame(loop);
