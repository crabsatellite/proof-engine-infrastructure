"""Offline reader for replay_benzel.py. All evidence states come from the Python model."""
HTML = r"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Benzel tilings · Proof Engine</title>
<style>
:root{--ink:#17333c;--teal:#046d65;--pale:#deeee6;--sep:#d1dfd9;--mut:#55696e;--hot:#b74621}
*{box-sizing:border-box}body{background:#f9f8f3;color:var(--ink);font:16px/1.55 system-ui,"Microsoft YaHei",sans-serif;margin:0}
main{max-width:1120px;padding:0 36px 50px;margin:auto}a{color:var(--teal);text-underline-offset:3px}button,select{font:inherit;cursor:pointer;color:inherit;padding:7px 13px;border-radius:7px;border:1px solid #bccbc5;background:#fff}button:hover{border-color:var(--teal)}
button[aria-pressed=true],button.next{background:var(--ink);color:#fff;border-color:var(--ink)}button:disabled{opacity:.4;cursor:default}button:focus-visible,select:focus-visible,input:focus-visible{outline:3px solid #cf6e32}
header,.row{display:flex;flex-wrap:wrap;align-items:center;gap:9px}header{justify-content:space-between;padding:20px 0;border-bottom:1px solid var(--sep);color:var(--teal);font-size:14px;font-weight:650;letter-spacing:.045em}
h1,h2,h3{line-height:1.18;margin:0}h1{font:500 clamp(34px,5vw,58px)/1.1 Georgia,serif;letter-spacing:-.028em;margin:30px 0 10px}h2{font-size:24px}h3{font-size:19px}
p{margin:12px 0}.deck{font-size:18px;color:var(--mut);max-width:900px}.paper{background:#fff;border:1px solid var(--sep);border-radius:17px;padding:24px;margin:22px 0}.board{display:grid;grid-template-columns:1fr 1.25fr;gap:32px}.shape{border-radius:12px;background:#edf2ed;display:flex;flex-direction:column;align-items:center;justify-content:center;padding:16px}
#tiles{width:100%;height:228px}.label{font-size:12px;color:var(--teal);letter-spacing:.09em;font-weight:700;text-transform:uppercase}.sub{font-size:14px;color:var(--mut)}.hot{color:var(--hot);font-weight:620}.spread{justify-content:space-between}
.sum{font-size:clamp(19px,3vw,31px);font-variant-numeric:tabular-nums;color:var(--teal);font-weight:600;line-height:1.4;overflow-wrap:anywhere;margin:12px 0}
.math{font:17px/1.6 Georgia,serif;background:#f6f6f0;padding:12px 15px;border-radius:8px;overflow-wrap:anywhere}
input{accent-color:var(--teal);width:100%}#diagram{width:100%;display:block}#caption{border-left:3px solid var(--teal);padding:4px 13px;background:#f3f7f4;margin:12px 0}
#state{border-radius:24px;padding:5px 13px;font-size:14px;font-weight:700}.open{color:#903713;background:#fae9dc}.reached{color:#006356;background:var(--pale)}
#mobile{display:none}.source{border-top:1px solid var(--sep);margin-top:28px;padding-top:19px}.source a{margin-right:15px;font-size:14px}summary{cursor:pointer;color:var(--teal);font-weight:650}
@media(max-width:760px){main{padding:0 14px 36px}.paper{padding:16px}.board{grid-template-columns:1fr;gap:18px}#tiles{height:210px}button,select{font-size:14px;max-width:100%}#diagram{display:none}#mobile{display:block;padding-left:22px}#mobile li{padding:4px}header{font-size:12px}.deck{font-size:16px}}
</style></head><body><main>
<header><span>PROOF ENGINE　/　INFRASTRUCTURE</span><button id="lang">中文</button></header>
<h1 id="title"></h1><p class="deck" id="lead"></p>
<div class="paper board">
<div class="shape">
<div class="row spread" style="width:100%"><div class="label" id="region"></div><span class="hot" id="kind"></span></div>
<svg id="tiles" role="img" viewBox="-150 -125 300 250"></svg>
<div class="row"><button id="prev" aria-label="Previous">←</button><strong id="number"></strong><button id="next" aria-label="Next">→</button></div>
</div>
<div><div class="label" id="small"></div><h2 id="count" style="margin:9px 0 16px"></h2>
<div class="row"><button id="m0">m = 0</button><button id="m1">m = 1</button></div>
<p id="explain"></p><div class="sum" id="equation"></div><p class="sub" id="why"></p>
</div></div>
<div class="paper">
<div class="row spread"><h2 id="nodes"></h2><span id="state" aria-live="polite"></span></div>
<p class="sub" id="intro"></p>
<div class="row"><button id="history"></button><button id="proof"></button></div>
<svg id="diagram" role="img" viewBox="0 0 1000 265"></svg><ol id="mobile"></ol>
<div class="row spread"><div class="row"><button id="back">←</button><button class="next" id="more"></button><button id="reset"></button></div>
<label id="what"><span id="omLabel"></span> <select id="omit"></select></label><strong id="progress"></strong></div>
<p id="caption"></p><div id="boundary" class="sub"></div>
</div>
<div class="paper"><h2 id="compute"></h2><p id="sample"></p>
<div class="math">T = 1 + zT³ &nbsp;·&nbsp; T(0) = 1<br>F(z) = T³(9 − 6T + 27T² − 35T³ + 11T⁴ + 2T⁵ − T⁶) / ((3 − 2T)(T² − 3T + 3))</div>
<p><label for="coefficient" id="mvalue"></label></p><input type="range" id="coefficient" min="0" value="0">
<div id="formula" class="sum"></div><div class="sub" id="check"></div>
<details><summary id="details"></summary><p id="formulaNote"></p>
<div class="math">R(p,q) = C(p + 2q, q) − C(p + 2q, q − 1)<br>
Aₘ = ∑<sub>x+y+w=m+1</sub> R(x,y)R(y,w)R(w,x)<br>
Cₘ = ∑<sub>x+y+w=m</sub> R(x+1,y)R(y+1,w)R(w+1,x)<br>
Hₘ = ∑<sub>x+y+w=m</sub> R(x,y)R(y+1,w)R(w+1,x)</div>
</details></div>
<div class="source"><h3 id="sources"></h3><p id="authority"></p><div id="links"></div></div>
</main>
<script>
"use strict";
const data=@@DATA@@, $=id=>document.getElementById(id), txt=(id,s)=>$(id).textContent=s;
let zh=navigator.language.startsWith('zh'), size=0, index=0, historyMode=true, step=5, omitted='';
const t=(en,cn)=>zh?cn:en, names={base:'基础检查',tiles:'铺砌问题',domain:'格点分组',defect:'唯一缺陷',paths:'三条带标号的路径',walks:'路径计数',ballot:'循环求和',good:'级数求值',series:'生成函数'};
const name=k=>zh?names[k]:data.labels[k], steps=()=>historyMode?5:7;
const explain=key=>({
 domain:t('Group cells into labelled triples using a periodic pattern. Boundary triples can be incomplete.','周期性地把格子划入带标号的三元组。边界上的组可能不完整。'),
 defect:t('A tile that breaks the regular pattern is a misplaced triangular stone or a straight bone crossing three groups. Here exactly one tile does so.','不合常规的拼块要么是相位错开的三角块，要么是横跨三组的直条。每种铺法恰有一块这样的拼块。'),
 paths:t('Remove the exceptional tile. Its position and three labelled paths describe the tiling reversibly.','移去缺陷块。它的位置和三条带标号的路径可以反向重建整种铺法。'),
 walks:t('Count paths that stay above or on the baseline by reflecting paths that first cross below it.','对首次越过下界的路径做反射，数出始终没有跌到基线以下的路径。'),
 ballot:t('Multiply the three path counts at each allowed position and sum over two stone classes and three bone orientations.','每个允许位置有三条路径，将其选择数相乘，再对两类三角块和三种直条方向求和。'),
 good:t('Evaluate the three sums as power series using the Lagrange–Good formula.','用拉格朗日–古德公式分别求出三项和的幂级数。'),
 series:t('Combine the three component series. The coefficient of zᵐ counts the original tilings.','合并三项级数。z 的 m 次项系数就是原问题的铺砌数。')
})[key];
function drawBoard(){
 const boards=data.boards[size],board=boards[index];
 const coords=([i,j])=>[i+j/2,-Math.sqrt(3)*j/2], pts=board.pieces.flat().map(coords);
 const xs=pts.map(p=>p[0]),ys=pts.map(p=>p[1]),cx=(Math.max(...xs)+Math.min(...xs))/2,cy=(Math.max(...ys)+Math.min(...ys))/2;
 const scale=Math.min(275/(Math.max(...xs)-Math.min(...xs)+1.2),229/(Math.max(...ys)-Math.min(...ys)+1.2));
 const palette=['#356a71','#6da594','#33516e','#7e899f','#93b8b6','#4c819a','#766885','#497461','#748b55'];
 let svg='';
 board.pieces.forEach((piece,k)=>{
  const color=k===board.defect?'#d25925':palette[k%palette.length];
  const points=piece.map(coords).map(([x,y])=>[(x-cx)*scale,(y-cy)*scale]);
  for(const [x,y] of points){
    const hex=Array.from({length:6},(_,j)=>{let a=(j*60+30)*Math.PI/180;return [x+scale*Math.cos(a)/Math.sqrt(3),y+scale*Math.sin(a)/Math.sqrt(3)].join(',')}).join(' ');
    svg+='<polygon points="'+hex+'" fill="'+color+'" stroke="#edf2ed" stroke-width="2.2"/>';
  }
  for(const [x,y] of points)for(const [u,v] of points)if(Math.abs(Math.hypot(x-u,y-v)-scale)<.01)svg+='<path stroke="'+color+'" stroke-width="'+scale*.48+'" d="M'+x+' '+y+' L'+u+' '+v+'"/>';
  for(const [x,y] of points)svg+='<circle fill="#fff" fill-opacity=".7" cx="'+x+'" cy="'+y+'" r="2.3"/>';
 });
 $('tiles').innerHTML=svg;
 const count=boards.length;
 txt('region','B('+(4+size)+', '+(4+2*size)+')');
 txt('number',(index+1)+' / '+count);
 txt('kind',board.kind==='bone'?t('Orange · bone','橙色 · 直条'):t('Orange · stone','橙色 · 三角块'));
 txt('count',t(count+' tilings, one defect each',count+' 种铺法，每种恰有一个缺陷'));
 $('tiles').setAttribute('aria-label',$('region').textContent+' '+$('number').textContent+' '+$('kind').textContent);
 txt('equation',equation(size));
 ['m0','m1'].forEach((v,i)=>$(v).setAttribute('aria-pressed',size===i));
}
function equation(m){let [a,c,h,f]=data.table[m];return a+' + '+c+' + 3 × '+h+' = '+f}
function diagram(){
 const state=historyMode?data.history[step]:omitted?data.omit[omitted]:data.stages[step];
 let keys=historyMode?data.stamps.map(r=>r[1]):data.derivation.map(r=>r[1]);
 const ok=k=>state.reachable.includes(k);
 const positions=historyMode?{base:[500,48],domain:[100,194],defect:[300,194],paths:[500,194],ballot:[700,194],series:[900,194]}:
 {tiles:[100,67],domain:[340,67],defect:[580,67],paths:[855,67],walks:[855,204],ballot:[580,204],good:[340,204],series:[100,204]};
 let svg='<defs><marker id="arr" markerWidth="7" markerHeight="7" refX="6" refY="3" orient="auto"><path d="M0 0L6 3L0 6Z" fill="#60867f"/></marker></defs>';
 const path=(d,active)=>'<path fill="none" d="'+d+'" stroke="'+(active?'#158071':'#9bada8')+'" stroke-width="2" '+(active?'':'stroke-dasharray="5 4"')+' marker-end="url(#arr)"/>';
 if(historyMode){for(const k of keys){let x=positions[k][0];svg+=path('M500 80 V117 H'+x+' V158',ok(k))}}
 else for(const [inputs,k] of data.derivation){
    for(const f of inputs){
     const [a,b]=positions[f],[x,y]=positions[k];
     const sign=x>a?1:-1;
     const line=a===x?'M'+a+' '+(b+32)+'V'+(y-36):
       f==='paths'&&k==='ballot'?'M815 99 V140 H580 V168':
       f==='ballot'&&k==='series'?'M555 172 V121 H100 V168':
       'M'+(a+sign*96)+' '+b+' H'+(x-sign*100);
     svg+=path(line,ok(k));
    }
 }
 for(const [k,[x,y]] of Object.entries(positions)){
   const blocked=omitted===k;
   const fill=blocked?'#fff1e8':ok(k)?'#d9eee6':'#f4f4f0';
   const ink=blocked?'#a44423':ok(k)?'#005b52':'#6d7878';
   const i=keys.indexOf(k);
   const line=i<0?t('START','起点'):historyMode?data.stamps[i][0]:blocked?t('REMOVED','已移除'):ok(k)?t('AVAILABLE','可用'):t('WAITING','待补');
   svg+='<g><rect x="'+(x-95)+'" y="'+(y-32)+'" width="190" height="64" rx="9" fill="'+fill+'" stroke="'+ink+'"/><text x="'+x+'" y="'+(y-5)+'" text-anchor="middle" font-size="15" font-weight="650" fill="'+ink+'">'+name(k)+'</text><text x="'+x+'" y="'+(y+17)+'" text-anchor="middle" font-size="12" fill="'+ink+'">'+line+'</text></g>';
 }
 $('diagram').innerHTML=svg;
 $('diagram').setAttribute('aria-label',keys.map(k=>name(k)+' '+(ok(k)?'✓':'…')).join(', '));
 $('mobile').innerHTML=keys.map((k,i)=>'<li style="color:'+(ok(k)?'#006356':'#7b6c64')+'">'+(ok(k)?'✓ ':'… ')+name(k)+' '+(historyMode?data.stamps[i][0]:'')+'</li>').join('');
 txt('state',state.closed?t('Target reached','已到达目标'):t('Target open','目标尚未到达'));
 $('state').className=state.closed?'reached':'open';
 txt('progress',omitted?t('What if?','假设检验'):step+' / '+steps());
 $('history').setAttribute('aria-pressed',historyMode);$('proof').setAttribute('aria-pressed',!historyMode);
 $('what').hidden=historyMode;
 $('back').disabled=!step||!!omitted;$('more').disabled=step===steps()||!!omitted;
 let line=step?explain(keys[step-1]):t('Start with the inputs. Advance one step at a time.','从输入开始，每次前进一步。');
 if(omitted)line=t('Remove ','移除「')+name(omitted)+t('. Steps now unavailable: ','」。以下步骤已不可用：')+keys.filter(k=>!ok(k)).map(name).join(' · ');
 if(historyMode&&step)line=data.stamps[step-1][0]+' UTC  /  '+data.stamps[step-1][3]+'    '+line;
 txt('caption',line);
 txt('intro',historyMode?t('24 August 2026 · Five recorded checks shown in time order. Each arrow represents a direct check from the foundation, including the assumptions in force at that time.','2026 年 8 月 24 日 · 五次检查按时间排列。每条箭头表示从基础出发的直接检查，沿用当时的假设。'):t('A reconstruction of the published argument. At a junction all incoming steps are required. Remove a step to see what remains available.','按公开论文重建的论证。每个汇合点都需要全部输入。试着移除一步，观察哪些结果还可以使用。'));
 txt('boundary',historyMode?t('The last four checks used the Conway–Lagarias result as an external assumption. The green target means the archived graph reached its stated goal under that assumption. The later public Lean development supplies a proof of that input.','后四次检查当时把 Conway–Lagarias 结果作为外部前提。绿色表示原图在该前提下达到了目标。后来公开的 Lean 代码补上了这项输入的证明。'):t('The arrows here explain the mathematics. This simulation uses Proof Engine reachability without rechecking Lean. Removing a step tests this route only.','这里的箭头解释数学论证。模拟使用 Proof Engine 计算可达性，没有重新运行 Lean。移除一步只检验图中的这条路线。'));
}
function coeff(){
 const m=+$('coefficient').value;
 txt('mvalue','m = '+m+'   ·   T₁₀₃('+(m+4)+', '+(2*m+4)+')');
 txt('formula',equation(m));
 txt('check',t('Matches the coefficient of z^'+m+' in F. '+(m<2?'Direct enumeration agrees.':'No direct enumeration at this size.'),'与 F 中 z 的 '+m+' 次项系数一致。'+(m<2?'直接枚举也一致。':'这一规模没有做直接枚举。')));
}
function render(){
 document.documentElement.lang=zh?'zh-CN':'en';txt('lang',zh?'English':'中文');
 txt('title',t('How many ways can we tile a benzel?','这个六边形区域有多少种铺法？'));
 txt('lead',t('Cover every cell once with triangles of three cells or straight bars of three. Allow just the triangle orientation shown and all three directions of bars. Follow the first-defect diagonal b = 2a − 4.','用三个格子组成的三角块或直条，每格恰好盖一次。三角块只允许图示的固定朝向，直条允许三个方向。这里考察第一条出现缺陷的对角线 b = 2a − 4。'));
 txt('small',t('01   /   Exact enumeration','01   /   逐一枚举'));
 txt('explain',t('Each white dot marks one cell. The orange tile is the only exception to a periodic grouping of cells. Step through every tiling or change the size.','每个白点代表一个格子。按周期给格子分组后，橙色是唯一例外的拼块。可逐个切换铺法，也可改变规模。'));
 txt('why',t('The two triangle cases contribute A and C. Each of the three bar directions contributes H. Adding the five counts gives A + C + 3H.','两类三角块分别贡献 A 和 C，三个方向的直条各贡献 H。五项相加得到 A + C + 3H。'));
 txt('nodes',t('02   /   How the result was reached','02   /   结论怎样得到'));
 txt('history',t('Recorded checks','历史检查'));txt('proof',t('Reconstructed proof','重建的证明'));
 txt('omLabel',t('Remove','移除'));txt('back',t('Back','上一步'));txt('more',t('Next step','下一步'));txt('reset',t('Start again','从头开始'));
 $('omit').replaceChildren(new Option(t('Nothing','不移除'),''),...data.derivation.map(([_,k])=>new Option(name(k),k)));$('omit').value=omitted;
 txt('compute',t('03   /   Two ways to compute each count','03   /   用两种方法计算每一项'));
 txt('sample',t('Set a = m + 4. Compare the ballot sums with coefficients of the power series below. The finite check goes through m = ','令 a = m + 4。比较路径计数与下式幂级数的系数。有限检查到 m = ')+(data.table.length-1)+t('. The general identity requires the proof.','。一般恒等式仍需证明。'));
 txt('details',t('How the sums are formed','如何计算这些和'));txt('formulaNote',t('R counts walks from height p to zero with q upward steps, never going below zero. C(n,k) is a binomial coefficient, taken as zero for k < 0. Sum over nonnegative triples.','R 记录从高度 p 走到零、向上走 q 步且全程非负的路径数。C(n,k) 是二项式系数，k 小于零时取零。对非负整数三元组求和。'));
 txt('sources',t('Evidence and credit','证据与出处'));
 txt('authority',t('Alex Chengyu Li · Finite-Defect Path Models for Peripheral Benzel Tilings. This reader replays a reduced history and demonstrates the later argument. It issues no proof certificate.','Alex Chengyu Li · 外围 Benzel 铺砌的有限缺陷路径模型。本页回放精简历史并演示后续论文的论证，不签发证明证书。'));
 const base='https://github.com/crabsatellite/peripheral-benzel-tilings/blob/5ba05cea4bd07823f324c084d4b153fd31a84ec4/';
 $('links').innerHTML=[['d4_extension.tex#L4-L16',t('Paper formula','论文公式')],['d4_extension.tex#L310-L370',t('Ballot sums','路径计数')],['lean4/D4KernelOnly/D4ConwayLagariasExport.lean#L13-L14',t('Earlier assumption proved','补全的前提')],['lean4/D4KernelOnly/D4GateSpecialization.lean#L86-L106',t('Lean endpoint','Lean 终点')]].map(([f,s])=>'<a href="'+base+f+'">'+s+' ↗</a>').join(' ');
 drawBoard();diagram();coeff();
}
$('lang').onclick=()=>{zh=!zh;render()};
$('prev').onclick=()=>{index=(index+data.boards[size].length-1)%data.boards[size].length;drawBoard()};
$('next').onclick=()=>{index=(index+1)%data.boards[size].length;drawBoard()};
for(const n of [0,1])$('m'+n).onclick=()=>{size=n;index=0;$('coefficient').value=n;drawBoard();coeff()};
for(const v of ['history','proof'])$(v).onclick=()=>{historyMode=v==='history';step=steps();omitted='';$('omit').value='';diagram()};
$('omit').onchange=e=>{omitted=e.target.value;step=steps();diagram()};
$('back').onclick=()=>{step--;diagram()};$('more').onclick=()=>{step++;diagram()};
$('reset').onclick=()=>{omitted='';$('omit').value='';step=0;diagram()};
$('coefficient').max=data.table.length-1;$('coefficient').oninput=coeff;render();
</script></body></html>
"""
