#set document(title:"水滴的边界为什么会变平？｜Maggi 定理 21.8（定稿）",author:"几何分析学习小组")
#let ink = rgb("#15334a")
#let teal = rgb("#006f6b")
#let orange = rgb("#ad4c19")
#let gray = rgb("#526678")
#let sans = ("Avenir Next","PingFang SC","Heiti SC")
#let jump(n,t)=link((page:n,x:0pt,y:0pt),text(fill:teal)[#t])
#let nearby=(
  (2, "路线图"),
  (5, "定理与假设"),
  (4, "能量比较"),
  (5, "定理与假设"),
  (6, "约化点"),
  (24, "附录 A–C　周长表示"),
  (27, "附录 D–F　拼接证明"),
  (33, "附录 J　相对等周"),
  (33, "附录 J　平移与计数"),
  (8, "两相密度"),
  (34, "附录 K.1　平面校准"),
  (30, "附录 G–I　变形与通量"),
  (12, "弱第一变分"),
  (35, "附录 K.2　端点极限"),
  (11, "核质量为何接近一"),
  (15, "正负高度消元"),
  (36, "附录 L　常数怎么选"),
  (19, "比较两个方向"),
  (18, "迭代的共同起点"),
  (19, "法向与弦的估计"),
  (6, "约化点的定义"),
  (5, "定理的三条结论"),
  (14, "均值不等式"),
  (6, "回到周长定义"),
  (6, "回到周长定义"),
  (21, "约化边界相对开"),
  (7, "回到拼接引理"),
  (7, "回到拼接引理"),
  (7, "回到拼接引理"),
  (12, "回到第一变分"),
  (12, "回到第一变分"),
  (12, "回到第一变分"),
  (8, "回到两相密度"),
  (11, "回到加权质量"),
  (14, "回到均值不等式"),
  (17, "回到旋转平面"),
  (5, "定理与假设"),
  (37, "证明索引"),
)
#set page(paper:"a4",margin:(top:23mm,bottom:22mm,x:22mm),
 header:context if counter(page).get().first()>1 {
   text(font:sans,size:8.8pt,fill:teal)[几何分析　/　水滴与正则性 #h(1fr) MAGGI　21.8 　 · 　 定稿]
   v(2pt);line(length:100%,stroke:0.45pt+rgb("#bfd6d6"))
 },
 footer:context if counter(page).get().first()>1 {
  let num=counter(page).get().first()
  let (dest,txt)=nearby.at(num - 1,default:(2,"路线"))
  text(font:sans,size:9pt,fill:gray)[#jump(2,"讲解路线")　/　#jump(38,"上台速查") #h(1fr) #jump(dest,txt + "　↗ " + str(dest)) #h(1fr) #counter(page).display("1 / 1",both:true)]
 })
#set text(font:("Libertinus Serif","Songti SC","Heiti SC"),size:13pt,lang:"zh",fill:ink)
#set par(leading:1.0em,spacing:1.3em,justify:true)
#set math.equation(numbering:none)
#show math.equation.where(block:false):set math.frac(style:"horizontal")
#show math.equation.where(block:true):set block(above:12pt,below:12pt)
#show strong: set text(font:sans,weight:"semibold",fill:teal)
#show heading.where(level:1):it=>block(above:5pt,below:14pt)[#text(font:sans,weight:"bold",size:20pt,fill:ink)[#it.body]]
#let sub(t)=block(above:13pt,below:7pt)[#text(font:sans,weight:"semibold",size:13pt,fill:teal)[#t]]
#let tag(t)=text(font:sans,size:9.5pt,weight:"semibold",fill:orange)[#t]
#let hand(a,b)=block(width:100%,fill:rgb("#f6f4ef"),inset:(x:10pt,y:8pt),breakable:false)[#set par(leading:.67em,spacing:.8em)
#text(font:sans,fill:orange,size:9.6pt,weight:"semibold")[台上节奏　·　#a] #v(4pt)
#text(size:11.1pt,fill:ink)[#b]]
#let part(t,title,k)={pagebreak();tag(t);h(1fr);text(font:sans,fill:gray,size:9pt)[#k];heading(level:1,title)}
#let cue(a,b)=block(fill:rgb("#ebf5f3"),stroke:(left:2pt+teal),width:100%,inset:(x:11pt,y:9pt),above:12pt,below:10pt)[#set text(size:11.45pt);#strong(a)　#b]
#let note(body)=block(width:100%,above:10pt,below:7pt)[#set text(size:11.2pt,fill:gray);#tag[讲者提示]　#body]
#let pic(n,t,w:87%)=block(width:100%,above:10pt,below:10pt)[#align(center)[#image("figures/"+n+".pdf",width:w) #v(2pt) #text(size:9.6pt,fill:gray)[#t]]]
#let src(s)=block(above:12pt)[#text(font:sans,size:9pt,fill:gray)[#s]]
#let Bc = math.overline($B$)
#let HH = math.cal($H$)
#let RR = math.RR
#let GG = smallcaps[Gauss–Green]
#let Div = math.op("div")
#let Tr = math.op("tr")
#let Spt = math.op("spt")
#let Lip = math.op("Lip")
#let av = math.op("av")
#let cof = math.op("cof")
#let supp = math.op("supp")
#let dx = $dif x$
#let dy = $dif y$
#let dd = math.dif
#let rd = $partial^* E$
#let U = math.cal($U$)
#let eqn(a,b)=block(width:100%,inset:10pt,fill:rgb("#f1f5f7"))[#tag(a) #b]
#v(12pt)
#text(font:sans,size:11pt,fill:teal,weight:"semibold")[GEOMETRIC ANALYSIS 　 / 　 90 MINUTES]
#v(20pt)
#text(font:sans,weight:"bold",size:29pt)[水滴的边界为什么会变平？]
#v(5pt)
#text(size:18pt,fill:teal)[从有限周长到 $C^(1,gamma)$ 正则性]
#v(10pt)
#text(size:13pt,fill:gray)[Francesco Maggi　·　Theorem 21.8　｜　中文展示讲稿与证明附录　｜　#text(fill:orange)[定稿]]
#v(22pt)
#image("figures/drop.pdf",width:100%)
#v(20pt)
#text(font:sans,size:14.5pt,weight:"semibold")[一滴水有弯曲的轮廓。为什么放得越大，#linebreak()它越像一张平面？]
#v(10pt)
我们把这个问题拆成三问。水和空气怎样在小球里分居两侧？怎样看出夹层里的面积接近一张平面的面积？知道边界夹在一个薄层里以后，怎样让薄层随着放大越来越薄，直到读出一个可微的函数？
#v(1fr)
#line(length:100%,stroke:.7pt+teal)
#text(size:10pt,fill:gray)[从变差上确界定义出发　 ·　 有限尺度证明　 ·　 附 Lean 模块索引]


#part[使用说明][先看清整条路线][排练用　·　此页不计时]
#set par(leading:.86em)
全场的核心是一次“改善”。当两相在半径 $r$ 的球里被厚度参数 $e$ 的薄层分开，且 $e$ 和 $Lambda r\/e$ 足够小时，转动平面，把半径缩至 $a r$，偏差就能从 $e r$ 降到 $(a^gamma e)(a r)$。#strong[球缩小，相对厚度也缩小。]前半场为第一次改善准备条件，中场完成它，后半场在附近每个中心反复使用它。
#table(columns:(15%,48%,37%),stroke:none,inset:(x:6pt,y:6pt),fill:(i,j)=>if j==0 {ink} else if calc.odd(j){rgb("#edf5f4")},
 ..("时间","这一段回答什么","得到什么").map(t=>text(fill:white,font:sans,size:10pt)[#t]),
 [#jump(3,"00–13 分")],[水滴的能量给边界什么限制？],[几乎极小性，误差 $Lambda r$],
 [#jump(6,"13–26 分")],[没有曲面时怎样量面积、作比较？],[两相都占正比例的体积],
 [#jump(9,"26–39 分")],[界面能夹多薄？加权面积有多大？],[有向薄层，$A(p)<=1+tau$],
 [#jump(12,"39–54 分")],[边界高度与周围的平均值有何关系？],[带误差的平均值不等式],
 [#jump(15,"54–66 分")],[怎样转动平面，让薄层变薄？],[$(r,e) -> (a r,a^gamma e)$],
 [#jump(18,"66–79 分")],[反复改善怎样变成一张可微的图？],[法向差与弦余项],
 [#jump(21,"79–85 分")],[图上每点都约化吗？坏点有多少？],[定理的三条结论],
 [#jump(23,"85–90 分")],[答疑],[两张半重平面])
#sub[讲述次序与证明次序]
台上先用第 06 段说明两相体积，再讲第 07 段的平移估计。证明时次序相反。第 07 段只用通量公式，由它得到附录 J 的等周不等式，第 06 段再引用附录 J。读稿时若担心循环，请按 04、07、J、05、06、08 的顺序读。
#sub[先认识五个词]
#strong[竞争集]是修改后的水域，用来和原水滴比较。#strong[周长测度] $mu$ 告诉我们一个区域里有多少界面面积。#strong[约化点]是平均法向趋于单位向量的边界点。#strong[有向薄层]把边界夹在两张平行平面之间，并指明哪侧是水。#strong[加权单位密度]指归一化核质量趋于一。
#sub[两种文字请分开听]
标有“直觉”的段落设想边界已是光滑的图，解释公式从何而来，不参与证明。其余文字从不假设边界是图。绿色框是值得留在黑板上的式子。
#sub[分工与附录]
四人时按 00–21、21–39、39–62、62–85 分钟交接，五人时后两段改为 39–54、54–70、70–85。接话的人先复述上一位最后写下的式子。附录 A–C 构造周长测度，D–F 证明拼接，G–I 证明第一变分，J–L 补等周、端点与常数。第 37 页对照 Lean，第 38 页可单独打印。时间紧时保留第 13–15 段，缩短引理的口头说明。
#note[初读可先看 #jump(17,"第 17 页的转动图")，再从 #jump(15,"第 15 页") 追问斜率怎样算出来。表中的时间和各页页脚都可以点击跳转。]

#set par(leading:1.0em)
#part[00–04 分钟][01　先剪掉一个尖角][动机　/　水滴的局部竞争]
窗玻璃上的一滴水，有圆弧，也有被玻璃拉住的边缘。今天只看远离玻璃和接触线的自由表面。取其中一小片放大，一侧是水，一侧是空气。表面张力想减小界面，那么界面上能不能留下一个尖角？
#pic("corner")[左图沿橙色虚线剪角，右图是剪完后的竞争集。浅青色表示水。]
在二维可以心算。设水占据一个直角，两条边各取长度 $r$。原来两段界面共长 $2r$，斜着剪断后只剩 $sqrt(2)r$，去掉的水是一个直角三角形。因此
$ "省下的边长"=(2-sqrt(2))r, quad "去掉的面积"=r^2/2. $
假如每去掉一单位面积的水至多要付代价 $Lambda$，尖角想留下，省下的就不能超过代价。
$ (2-sqrt(2))r <= (Lambda r^2)/2. $
同除以 $r>0$，再让 $r$ 变小。左侧是固定的正数，右侧趋于零，矛盾。所以只要 $r$ 足够小，剪掉总是划算。
#sub[决定胜负的是两个幂次]
尺度缩小到十分之一，边长也缩到十分之一，面积却缩到百分之一。#strong[在小尺度上，界面比体积重要。]后面每一页的误差 $Lambda r$ 都来自这一阶之差。
#cue[向听众提问][这说明每个边界点都有切线吗？先停几秒。我们只排除了一种现成的尖角。真正的边界可能连曲线都画不出来，甚至不知道它在小球里有几层。今天要从“剪了不划算”这一条信息出发，把曲面造出来。]
#v(1fr)
#hand[画图 1 分钟，推导 2 分钟，提问 1 分钟][先请大家猜，水滴缩小十倍，省下的长度和去掉的面积各缩小几倍？把 $r$ 与 $r^2$ 留在黑板左侧。#strong[过渡]　“每单位面积至多付 $Lambda$”是我们临时假定的，下面从能量把它推出来。]

#part[04–08 分钟][02　水滴怎样变成一个不等式][模型　/　尺度]
#set par(leading:.9em)
削角能省下界面能，却要付出改变体积的代价。现在对任意局部改动比较两笔账，找出所有小球共用的 $Lambda$。

设 $A$ 是工作区域，水占据 Borel 集 $E$，修改后占据 Borel 集 $F$。设 $B=B_(r)(x)$，改动满足 $overline(E triangle F) subset B$，$Bc _(r)(x) subset A$，$P(E;B)<infinity$。先假定局部体积可以自由改变。取表面张力 $sigma>0$，体积势能密度 $V$ 在#strong[整个] $A$ 上可测且本质有界。小球内的能量是
$ cal(F)(E;B)=sigma P(E;B)+integral_(E inter B) V(y) dif y. $
这里 $P(E;B)$ 是开球内的界面面积，球面上的切口不计。若 $P(F;B)=infinity$，要证的比较已成立。否则假设 $E$ 在这些竞争集里能量最小，得到
$ sigma (P(E;B)-P(F;B)) &<= integral_B (chi_F-chi_E)V dif y
<= norm(V)_(L^infinity (A)) abs(E triangle F). $
$E triangle F$ 由恰好属于其中一个集合的点组成，也就是水变成空气或空气变成水的位置。令 $Lambda=norm(V)_(L^infinity (A)) \/ sigma$。这个数由 $A$ 上的势能界和表面张力决定，换一个小球不用重选，只需再把允许半径 $r_0$ 取小，使 $Lambda r_0<=1$。若 $V$ 仅局部有界，就先固定闭包紧含于 $A$ 的开区域，把它当作新的 $A$。
#cue[几乎极小性][$ P(E;B) <= P(F;B)+Lambda abs(E triangle F). $]
真实水滴还常要求总体积固定，剪掉的水须在别处补回。如果远处补偿的能量代价不超过 $C abs(E triangle F)$，增大 $Lambda$ 后仍得到同一形式。今天把上式当作数学假设，不证明这种补偿。
#sub[把小球放大成单位球，误差还剩多少？]
记 $m=n-1$，这是界面的维数。令 $E'=(E-x)/r$、$F'=(F-x)/r$。周长带因子 $r^m$，体积带因子 $r^(m+1)$，两边除以 $r^m$ 得
$ P(E';B_1)<=P(F';B_1)+Lambda r abs(E' triangle F'). $
放大以后，误差系数从 $Lambda$ 变成 $Lambda r$。球越小，$E$ 在单位球里就越接近真正的面积极小。
#v(1fr)
#hand[模型 1 分钟，积分 2 分钟，缩放 1 分钟][指着不等式最右端说，只要数出有多少位置换了相，就能估计代价。#strong[过渡]　物理到此为止，以后只用这个比较式。下面说清要由它证明什么。]

#part[08–13 分钟][03　要证明哪三个结论][定理　/　Maggi 21.8]
#set par(leading:.86em)
取 $n=m+1>=2$，$A subset RR^n$ 开，$E$ 为 Borel 集，在 $A$ 内局部有限周长。设 $Lambda>=0$，$r_0>0$，$Lambda r_0<=1$。满足 $0<r<r_0$ 且 $Bc _(r)(x) subset A$ 的球称为#strong[允许球]，$Bc _r$ 表示闭球。假设在每个允许球里，对每个满足 $overline(E triangle F) subset B_(r)(x)$ 的 Borel 竞争集 $F$，几乎极小性都成立。
#sub[先排除假的边界点]
给水滴添一个孤立点，体积和周长都不变，拓扑边界却多出一点。这种点不可能正则，也没有物理意义。所以先选好代表，要求边界点恰好是周围总有界面的点。对每个 $x in A$，
$ x in partial E quad <==> quad "对每个满足" Bc _(r)(x) subset A "的" r>0, quad P(E;B_(r)(x))>0. $
记 $Sigma=A inter partial E$ 为全部边界点。其中平均法向趋于单位向量的点组成 $Sigma_"reg"=A inter rd$，即约化边界，精确定义在下一页。
#cue[定理 21.8][
一、给定任意 $0<gamma<1/2$，每个 $x in Sigma_"reg"$ 附近的边界可在正交坐标下写成 $C^(1,gamma)$ 图像。\
二、$Sigma_"reg"$ 在 $Sigma$ 中相对开。\
三、$Sigma_"reg" subset Sigma$ 且 $HH^m (Sigma without Sigma_"reg")=0$。]
第一条说，好点附近的边界是某个函数 $g$ 的图，$g$ 可微，并且导数变化得不太快，
$ norm(D g(p)-D g(q)) <= C norm(p-q)^gamma . $
第二条说，一个点好，附近#strong[所有]边界点都好，没有例外。第三条说坏点的 $m$ 维面积是零，但坏点可以存在。
#sub[难在哪里，打算怎么做]
平均方向稳定，还不能逐点控制边界的位置。我们先把平均信息变成位置信息，让水和空气分居薄层两侧。再把薄层越变越薄。最后比较不同中心、不同尺度的薄层，造出 $g$ 并求导。
#sub[记号约定]
$abs(S)$ 对集合表示体积，对向量表示长度。$E^c$ 是空气，$chi_E$ 是水的示性函数，$HH^m$ 是 $m$ 维 Hausdorff 测度。估计常数 $c,C$ 可逐行变化，但从第 09 段起小写 $c$ 固定为平面归一化常数。
#src[定理入口　Global218.lean　／　SupPerimeter.lean　／　GlobalChart.lean]
#v(1fr)
#hand[条件 2 分钟，结论 2 分钟，路线 1 分钟][左边黑板保留 $Sigma$ 和 $Sigma_"reg"$。提醒大家，“几乎处处好”很快就有，费时间的是“一点好，周围全好”。#strong[过渡]　可是边界还不是曲面，式子里的 $P(E;B)$ 究竟怎么量？]

#part[13–17 分钟][04　边界还没画出来，怎样量面积？][定义　/　附录 A–C]
#set par(leading:.93em)
怎样用水滴内部的积分测量外面的面积？对光滑水滴，散度定理把风场 $X$ 穿出表面的通量写成 $integral_E Div X dif x$。风速不超过一时，通量不超过面积。让风场逼近单位外法向，通量也逼近面积。由此定义
$ P(E;U)=sup_X integral_E Div X dif x, quad
 X in C_c^1(U;RR^n), quad norm(X)_infinity <= 1. $
局部有限周长指对每个闭包紧含于 $A$ 的开集 $U$，这个数都有限。附录 A、B 由此造出 $U$ 上的有限测度 $mu$ 和 Borel 向量场 $nu$，在 $mu$ 几乎处处 $norm(nu)=1$，且
$ integral_E Div X dif x=integral X dot nu dif mu, quad P(E;U)=mu(U). $
这是#strong[通量公式]。$mu(B)$ 量出球内界面面积。取水的外法向 $nu$，则 $D chi_E=-nu mu$。它只在 $mu$ 几乎处处确定，尚无连续性保证。不同邻域的表示相容，见附录 C。
#sub[什么叫一个点的法向明确？]
要讨论指定点，就取小球平均。对 $x in Sigma$ 和充分小的 $r>0$，设
$ N_(r)(x)=(integral_(B_(r)(x)) nu dif mu)/(mu(B_(r)(x))). $
若 $r arrow.b 0$ 时 $N_(r)(x)$ 收敛到一个#strong[单位]向量 $v$，就称 $x$ 约化，写 $x in rd$，$nu_(E)(x)=v$。为什么强调长度是一？方向杂乱时箭头互相抵消，平均值就会变短。准确地说，对任意单位向量 $v$，
$ 1/(mu(B_r)) integral_(B_r) norm(nu-v)^2 dif mu=2(1-v dot N_(r)(x)). $
所以 $N_(r)(x) -> v$ 等价于法向偏离 $v$ 的均方值趋零。
#cue[现在知道什么，还缺什么][用球微分定理，$N_(r)(x) -> nu(x)$ 对 $mu$ 几乎处处的 $x$ 成立，所以约化点占满周长测度。法向的平均偏差小，仍需排除少量界面偏离平面很远的情形。]
#src[Polar.lean　·　Balls.lean　·　LocalAgreement.lean。下文平均也可用闭球，理由见附录 C。]
#v(1fr)
#hand[上确界 1 分钟，表示 1 分钟，均方偏差 2 分钟][画两组箭头，一组同向，一组相互抵消。再问，箭头几乎平行，边界就一定贴着同一张平面吗？#strong[过渡]　要使用几乎极小性，先得会造竞争集。]

#part[17–21 分钟][05　只换掉小球内部，怎样控制接缝？][拼接　/　附录 D–F]
#set par(leading:.93em)
几乎极小性要求我们拿出竞争集。最自然的办法是把小球里的水换成一个简单集合 $H$，比如全部挖空、全部填满，或换成半空间。麻烦在接缝。直接沿一个球面剪开，球面上新露出的面积可能很大。我们能利用的自由是#strong[剪在哪里]。
#sub[让一族剪法共同分担接缝]
设 $B=B_(r)(x)$ 为允许球。$H$ 是 Borel 集，在 $Bc _(r)(x)$ 的开邻域内有周长测度 $mu_H$，$H=emptyset,RR^n$ 时取 $mu_H=0$。取权重 $0<=phi<=1$，支撑紧含于 $B$，$Lip(phi)<=L$，$L>0$。对 $0<t<1$，在 $phi>t$ 处采用 $H$，其余保留 $E$，得到 $G_t$。两者不同之处都在 $S=(E triangle H) inter B$ 里，并且 $overline(E triangle G_t) subset supp phi subset B$。

先看选阈值的直觉。若 $t$ 均匀随机，位置 $y$ 被替换的概率正好是 $phi(y)$。旧界面平均拿掉 $integral phi dif mu$，新界面平均添上 $integral phi dif mu_H$。

接缝呢？先设 $phi$ 只随到 $x$ 的距离变化，在宽 $1/L$ 的壳层里从一线性降到零。每个 $t$ 对应壳层里的一个球面。用球面上两集合不同处的面积估计接缝。把这个面积沿半径积分，就是壳层中两集合不同处的体积，至多 $abs(S)$。除以宽度 $1/L$，平均接缝至多为 $L abs(S)$。把新旧界面与接缝合并计费，总有一个 $t$ 的总代价不超过平均值。
#cue[拼接引理][存在阈值 $t in (0,1)$，使 $G_t$ 在 $B$ 的邻域内有周长表示，并满足
$ P(G_t;B) <= P(E;B) - integral phi dif mu + integral phi dif mu_H + L abs(S). $]
附录 D–F 用光滑逼近和 Fatou 引理证明一般权重下的估计。阈值只由代价选出，对所有测试场同时有效。
#sub[代入几乎极小性]
因为 $mu(B)<=P(G_t;B)+Lambda abs(E triangle G_t)$ 且 $E triangle G_t subset S$，消去有限量 $mu(B)$，得到
$ integral phi dif mu <= integral phi dif mu_H + (L+Lambda) abs(S). $
左边是 $E$ 的加权面积，右边全是可以计算的量。这就是#strong[加权比较式]，我们用它两次。
- 第 06 段取 $H$ 为空集或全空间，右边只剩体积，得到粗的上界。
- 第 09 段取 $H$ 为半空间，右边是平面的面积，得到精确的系数。
#v(1fr)
#hand[画截断 1 分钟，拼接 2 分钟，比较 1 分钟][黑板上保留加权比较式，把 $H$ 圈起来。若有人问阈值是否依赖测试场，请翻附录 F。#strong[过渡]　先选两个最简单的 $H$，全是水，或者全是空气。]

#part[21–26 分钟][06　水和空气都不会只剩一丝][两相密度　/　附录 J]
#set par(leading:.8em)
#show math.equation.where(block:true):set block(above:8pt,below:8pt)
后面想从“这里有一个空气点”推出“这里有一团空气”。所以先要排除一种情形，边界点 $x$ 周围几乎全是水，只夹着一丝空气。固定 $x in Sigma$ 和允许球 $B_(R)(x)$。对 $0<t<=R$ 记少数相的体积
$ V(t)=min(abs(E inter B_(t)(x)),abs(E^c inter B_(t)(x))), quad f(t)=V(t)^(1\/n). $
$f$ 是少数相的“线性尺寸”，随半径不减。目标是 $f(R)>=c_0 R$，$c_0>0$ 只依赖维数。

#strong[想法。]体积小，挖掉它就很便宜，于是周长小。周长小，等周不等式又说体积更小。两句话轮流使用，少数相会在正半径处消失，与 $x$ 是边界点矛盾。
#sub[第一句　体积小，所以周长小]
对 $0<s<t<=R$，若半径 $t$ 内水少就取 $H=emptyset$，空气少就取 $H=RR^n$。权重在半径 $s$ 内为一，到 $(s+t)/2$ 线性降为零，$L=2/(t-s)$。在允许球 $B_(t)(x)$ 内用加权比较式，$abs(S)=V(t)$，
$ mu(Bc _(s)(x)) <= (2/(t-s)+Lambda)V(t) <= 3/(t-s) V(t), $
因为 $Lambda(t-s)<=Lambda r_0<=1$。由此 $V(t)>0$，否则 $mu(Bc _(t/2)(x))=0$，$x$ 就不在支撑上。若 $2s<r_0$、$Bc _(2s)(x) subset A$，取 $t=2s$，用 $V(2s)<=omega_n (2s)^n/2$ 得 $mu(Bc _(s)(x))<=C s^m$，$C=3 dot 2^m omega_n$，$omega_n=abs(B_1)$。
#sub[第二句　周长小，所以体积更小]
附录 J 证明相对等周不等式 $f(s)^m<=I mu(Bc _(s)(x))$。它对任何有限周长集成立，只用通量公式和下一段的平移估计，#strong[不用本页]，所以没有循环。两句合并，记 $D=3I$，
$ f(s)^(m) (t-s)<=D f(t)^(m+1). $
右边多一份 $f(t)$。只要它够小，就能抵消每一步除以 $t-s$ 的损失。
#sub[轮流使用，在 $R/2$ 处得到矛盾]
设 $t_j=R/2+R 2^(-j-1)$，则 $t_0=R$，$t_j-t_(j+1)=(R/4)2^(-j)$。反设 $4 dot 2^m D f(R)<R$，归纳证明 $f(t_j)<=2^(-j) f(R)$。若第 $j$ 步成立，
$ f(t_(j+1))^m <= (4D)/R 2^j f(t_j)^(m+1)
<= (4 dot 2^m D f(R))/R dot 2^(-m(j+1)) f(R)^m <= 2^(-m(j+1)) f(R)^m. $
因此 $0<f(R/2)<=f(t_j) -> 0$，矛盾。半径停在 $R/2$ 才有矛盾，若半径也趋零，体积趋零毫不稀奇。
#cue[两相密度][$f(R)>=c_0 R$，$c_0=(4 dot 2^m D)^(-1)$，即 $V(R)>=c_0^n R^n$。代回等周不等式，还有 $mu(Bc _R (x))>=(c_0^m\/I) R^m$。]
#v(1fr)
#hand[切球 2 分钟，反向迭代 3 分钟][在数轴上标出 $R$、$3R/4$、$5R/8$、$R/2$，箭头指向 $R/2$。#strong[过渡]　边界点周围，两相都占固定的最低比例。接着数一数，一相有多少会跑到另一相的位置上去。]

#part[26–31 分钟][07　法向朝上，向上走却进入水里？][单向平移　/　附录 J]
把单位向量 $v$ 想成向上，水在下，空气在上。从一个空气点向上走，终点却是水，这种点对就是反常的。这一页证明，法向越整齐，反常点对越少。结论对#strong[任意]单位向量 $v$ 和任意闭包在 $A$ 内的球成立，不要求球心约化，也不用几乎极小性，所以附录 J 可以先用它证明等周不等式。
#sub[让一个探针沿位移滑过去]
取开球 $B$，$Bc subset A$，位移 $w$，令 $U=B inter (B-w)$，这样起点和终点都在 $B$ 里。取 $psi in C_c^1(U)$，$0<=psi<=1$，记录探针滑动时覆盖的水量
$ J(t)=integral_E psi(y-t w)dif y, quad 0<=t<=1. $
由于球凸，滑动途中支撑始终紧含于 $B$。$J$ 的导数是一个散度积分，由通量公式，
$ J'(t)=-integral psi(y-t w) w dot nu(y) dif mu(y). $
增加水量的贡献来自 $-w dot nu>0$ 的界面，那里法向与位移成钝角或反向。
#sub[法向接近 $v$ 时，这种界面很少]
设 $L>0$ 且 $norm(w)^2<=2L v dot w$，这要求 $w$ 大致向上。展开得 $norm(L v-w)^2=L^2-2L v dot w+norm(w)^2<=L^2$，故 $norm(L v-w)<=L$，于是
$ -w dot nu=(L v-w)dot nu-L v dot nu<=L(1-v dot nu). $
右边含有第 04 段见过的方向偏差 $1-v dot nu$。对 $t$ 从 $0$ 到 $1$ 积分，
$ integral_U psi(y)(chi_(E)(y+w)-chi_(E)(y))dif y=J(1)-J(0) <= L integral_(Bc ) (1-v dot nu)dif mu. $
括号在“空气进入水”的起点上为 $+1$，反向为 $-1$，其余为零。让 $psi$ 逼近第一类起点的示性函数并避开第二类，附录 J 写出逼近，得到
#cue[单向平移估计][对任意满足上述条件的 $v,L,w$，
$ abs({y in U:y in E^c, y+w in E}) <= L integral_(Bc ) (1-v dot nu)dif mu. $]
#sub[读懂系数 $L$]
右边是面积乘长度，正是体积。$w!=0$ 与 $v$ 同向时可取 $L=norm(w)/2$。$w$ 倾斜而 $v dot w>0$ 时取 $L=norm(w)^2/(2v dot w)$，位移越接近水平，$L$ 越大。所以下一段会让两团点在竖直方向明显分开。$w=0$ 时左边是空集，结论显然。
#src[对应 Sweep.lean、Translate.lean。附录 J 给出从探针到集合体积的逼近。]
#v(1fr)
#hand[移动探针 2 分钟，方向不等式 2 分钟，取极限 1 分钟][用粉笔画一个小圆，沿 $w$ 滑动。起初罩着空气，后来罩着水，积分就增大。#strong[过渡]　若有一团水整个悬在一团空气上方，反常点对会有多少？]

#set par(leading:.92em)
#show math.equation.where(block:true):set block(above:10pt,below:10pt)
#part[31–35 分钟][08　从平均趋平到整片趋平][点对反证　/　有向薄层]
约化点只告诉我们法向在平均意义下趋于 $v$。现在把它变成对#strong[每一个点]的限制。设 $x in Sigma_"reg"$，$v=nu_(E)(x)$。要证明，对任意固定的 $d>0$，当 $r>0$ 足够小时，$Bc _(r)(x)$ 中满足
$ y in overline(E) => v dot (y-x)<=d r, quad
 y in overline(E^c) => v dot (y-x)>=-d r. $
这叫参数为 $d$、方向为 $v$ 的#strong[有向薄层]。上方全是空气，下方全是水，边界夹在中间。
#pic("slab",w:62%)[橙色虚线是薄层的边缘。“有向”指我们知道哪一侧是水。]
#sub[若有水点高悬在空气点上方，就数点对]
取 $16r<r_0$ 且 $Bc _(16r)(x) subset A$。反设有任意小的这种 $r$，使 $Bc _(r)(x)$ 内有水的闭包点 $a$ 比空气的闭包点 $b$ 高出超过 $d r$，即 $v dot (a-b)>d r$。令 $s=min(1,d/4)r$，取空气团 $S=E^c inter B_(s)(b)$ 与水团 $T=E inter B_(s)(a)$。由第 06 段，两团体积都至少为 $c s^n$，$c$ 与 $r$ 无关。小球足够小，两团仍然上下分开。对 $y in S$、$z in T$，$w=z-y$ 满足
$ norm(w)<4r, quad v dot w>(d r)/2, quad norm(w)^2<=2 dot (16r)/d v dot w. $
于是每对 $(y,z)$ 都是反常点对，这样的点对一共有 $abs(S)abs(T)$ 那么多。在 $B_(8r)(x)$ 内用上一段，$L=16r/d$，按位移 $w$ 统计，
$ abs(S)abs(T)&=integral_(B_(4r)(0)) abs(S inter (T-w))dif w
<= abs(B_(4r)) (16r)/d integral_(Bc _(8r)(x))(1-v dot nu)dif mu. $
由粗上界，$mu(Bc _(8r))<=C(8r)^m$，这里用到 $16r$ 的比较球。约化又使偏差的平均趋零，故右边为 $r^n dot r dot o(r^m)=o(r^(2n))$。

左边至少为 $c^2 s^(2n)$，而 $s/r$ 是固定正数。令 $r arrow.b 0$ 矛盾。因 $x in partial E$ 同属两相的闭包，分别取 $b=x$ 和 $a=x$，就得到开头两式。
#note[闭包点处的密度。若 $B_(s/2)(a)$ 除零测集外全是这一相，直接取体积。否则球内有边界点，以它为心、半径 $s/2$ 用第 06 段。Lean 的质量上界取自约化点的 Represents.upper，不经 $16r$，也有效。]
#v(1fr)
#hand[反设 1 分钟，位移界 1 分钟，点对计数 2 分钟][把幂次写在一起。位移球给 $r^n$，系数给 $r$，周长给 $r^m$，合起来恰是 $r^(2n)$，方向偏差再多给一个趋零因子。#strong[过渡]　边界夹进了薄层，但薄层里会不会叠着好几层？]

#part[35–39 分钟][09　薄层里的面积为什么接近一张平面？][加权单位密度　/　附录 K]
在两倍球也允许的尺度，第 06 段只给出周长与 $r^m$ 同阶。现在要把一张平面的加权面积定为一，再看水面与它差多少。

设 $x in Sigma$，$B_(r)(x)$ 为允许球，闭球内有方向 $v$、参数 $e>0$ 的有向薄层。取 $z in partial E$，$abs(z-x)<=r/4$，过 $z$ 作外法向为 $v$ 的半空间 $H$。记 $l_+=max(l,0)$，取紧支于球内的 $C^1$ 权重，
$ K_(p)(u)=(1/4-abs(u-p)^2)_+^2, quad phi_(z)(y)=K_0((y-z)/r). $
它只看 $Bc _(r/2)(z)$，仍在大球内部，$0<=phi_z<=1$，$Lip(phi_z)<=4/r$。选常数 $c>0$，使平面恰好得到一，即 $c integral phi_z dif mu_H=r^m$。
#sub[$E$ 与半空间互相替换]
令 $S=(E triangle H) inter B_(r)(x)$。用第 05 段分别从 $E$ 换到 $H$、从 $H$ 换到 $E$，阈值可不同。前者用几乎极小性，后者用半空间的极小性（附录 K.1，$Lambda=0$）。因 $4/r+Lambda<=5/r$，
$ abs(integral phi_z dif mu-integral phi_z dif mu_H)<=5/r abs(S). $
#sub[薄层越薄，$S$ 的体积越小]
$z$ 离过 $x$ 的平面至多 $e r$，所以 $S$ 落在距新平面至多 $2e r$ 的条带内。若 $5 N e<=1$，沿 $v$ 每隔 $5e r$ 放一份副本，$N$ 份两两不交，且都在 $B_(2r)(x)$ 内。于是 $N abs(S)<=abs(B_(2r))$，这里只比较体积，不要求 $B_(2r)(x) subset A$。把不等式乘以 $c\/r^m$，再代入体积界，就有
$ c/r^m dot 5/r abs(S) <= (5c)/(r^(m+1)) (omega_n (2r)^n)/N = (5c 2^n omega_n)/N. $
#cue[不同球心共用同一个误差界][给定 $tau>0$，先选足够大的整数 $N$，再要求 $e<=1/(5N)$。则对所有这些边界中心 $z$ 同时有
$ abs(c/r^m integral phi_z dif mu -1)<=tau. $]
多出一整张平面的代价是 $r^m$ 级，比较所容许的误差却只有 $r^m\/N$ 级。

若 $x$ 约化，取 $z=x$。第 08 段保证所有充分小的半径都满足上述厚度要求。因此核质量趋于一。这里量的是加权面积，每条竖线是否只交一次还要等第 18 段。
#src[FlatBV.lean　·　Calibration.lean　·　Strip.lean　·　Multiplicity.lean]
#v(1fr)
#hand[双向比较 2 分钟，条带平移 1 分钟，量词 1 分钟][沿法向画三个不交的窄条，能塞进的副本越多，单份体积越小。#strong[过渡]　位置有了界，面积也校准了。怎样让薄层变薄？看水面被轻推时的反应。]

#set par(leading:.9em)
#part[39–44 分钟][10　轻推一下水面，能读出什么？][第一变分　/　附录 G–I]
薄层要变薄，得知道边界的形状受什么方程约束。可微函数在内点取极小值时导数为零。这里同样把水面轻推一下，对面积求导。由于只有几乎极小性，导数不必为零，但会被 $Lambda$ 控制。

设 $B=B_(r)(x)$ 为允许球，$X in C_c^1(B;RR^n)$，令 $Phi_(t)(y)=y-t X(y)$，$E_t=Phi_(t)(E)$。$t$ 很小时 $Phi_t$ 是微分同胚，球外不动，故 $E_t$ 是允许的竞争集，见附录 G。
#sub[面积怎样变]
记 $J_t=I-t D X$，$C_t=det(J_t)J_t^(-T)$ 为余子式矩阵，它描述面积元如何被拉伸。附录 H 只用体积换元证明
$ P(E_t;B)=integral_B norm(C_t nu)dif mu. $
由 $det(J_t)=1-t Tr(D X)+o(t)$、$J_t^(-T)=I+t(D X)^T+o(t)$，又因范数在单位向量 $nu$ 处的导数是与 $nu$ 作内积，
$ dd/(dd t) norm(C_t nu) |_(t=0) = nu dot D X nu - Tr(D X). $
令 $P=I-nu ⊗ nu$ 为去掉法向分量的投影，记 $Div_P X=Tr(P D X)=Tr(D X)-nu dot D X nu$，上式就是 $-Div_P X$。它的意思是，只有#strong[沿界面方向]的伸缩影响一阶面积变化。这是逐点的矩阵运算，只用到 $norm(nu)=1$，不需要光滑曲面。
#sub[改动了多少水]
附录 I 证明，$t arrow.b 0$ 时 $abs(E triangle E_t)<=t(integral_B norm(X)dif mu+o(1))$。直观上，界面每一小片至多扫过厚度 $t norm(X)$。代入 $P(E;B)-P(E_t;B)<=Lambda abs(E triangle E_t)$，除以 $t$ 后取极限，
$ integral_B Div_P X dif mu <= Lambda integral_B norm(X)dif mu. $
对 $-X$ 再做一次，得到
#cue[弱第一变分][$ abs(integral_B Div_P X dif mu)<=Lambda integral_B norm(X)dif mu. $
对每个测试场 $X$ 都成立。选什么 $X$，就读出什么信息。]
#note[不要在黑板上先画光滑曲面再写面积公式，那样就预设了要证明的正则性。]
#v(1fr)
#hand[面积微分 2 分钟，体积估计 1 分钟，极小性 2 分钟][把 $P(E;B)-P(E_t;B)$ 完整写出，负号就不会错。若 $Lambda=0$，两次比较给出等号。#strong[过渡]　我们有了无穷多个不等式。哪一个 $X$ 能告诉我们边界的高度？]

#set text(size:12.5pt)
#part[44–49 分钟][11　怎样想到这个测试场？][课堂核心计算之一]
#set par(leading:.76em)
#show math.equation.where(block:true):set block(above:7pt,below:7pt)
#sub[直觉　先看一张理想薄膜]
设界面是有界域 $Omega subset RR^m$ 上小斜率的光滑图 $t H$，$nabla H$ 有界。这里 $H$ 是函数，与前面的半空间无关。由 $sqrt(1+a)=1+a/2+O(a^2)$，面积是
$ integral_Omega sqrt(1+t^2 abs(nabla H)^2) dif q=abs(Omega)+t^2/2 integral_Omega abs(nabla H)^2 dif q+O(t^4). $
去掉外力与体积约束，固定边值，让 $H$ 极小化二次项。对任意 $eta in C_c^infinity (Omega)$，
$ 0=dd/(dd lambda) [1/2 integral_Omega abs(nabla (H+lambda eta))^2 dif q]_(lambda=0)=integral_Omega nabla H dot nabla eta dif q=-integral_Omega eta Delta H dif q, $
故 $Delta H=0$。调和函数等于自己在周围的平均值。#strong[于是希望在未知边界上也证明，高度与周围的平均高度相差很小。]
#sub[证明　先试径向场，再修补它]
回到允许球 $B_(r)(x)$，$x in Sigma$。取 $z in partial E$，令 $u=(y-x)/r$，$p=(z-x)/r$，$abs(p)<1/2$，$xi=u-p$。我们要平均的量是仿射函数
$ f(y)=1+b dot u, quad b in RR^n, quad 0<=f<=2 quad (mu"-几乎处处于" Bc _(r)(x)"内"). $
取 $s=(t^2/4-abs(xi)^2)_+$，$0<t<1$，它在半径 $t/2$ 处降到零。平均值公式来自不同半径的比较，所以先试从 $z$ 向外推的场 $r f s^2 xi$。因子 $f$ 是要平均的量，$s^2$ 负责截断，$r$ 抵消对 $y$ 求导的 $1/r$。先在 $s>0$ 内对 $xi$ 求导，$nabla f=b$，$nabla s=-2xi$，故 $nabla (f s^2)=s^2 b-4f s xi$。对标量 $g$ 和常向量 $b$，
$ Div_P (g xi)=m g+P xi dot nabla g, quad Div_P (g b)=P b dot nabla g. $
取 $g=f s^2$，由 $P=P^T=P^2$ 和 $abs(P xi)^2=abs(xi)^2-(nu dot xi)^2$，得到
$ Div_P (f s^2 xi)=f (m s^2 -4 s(abs(xi)^2-(nu dot xi)^2))+s^2 b dot P xi. $
末项符号不定，必须除掉。注意 $nabla(s^3/6)=-s^2 xi$，因此 $Div_P (s^3 b/6)=-s^2 b dot P xi$，正好与它抵消。所以取
$ X(y)=r (f(y)s^2 xi+s^3/6 b), quad
 Div_P X=f (m s^2 -4 s abs(xi)^2)+4f s(nu dot xi)^2. $
$X$ 的支撑在 $Bc _(r t/2)(z)$ 内。正部的平方与立方在截断处有连续的一阶导数，故 $X in C_c^1$。
#cue[记住这个正号][在 $f>=0$ 处，$+4f s(nu dot xi)^2>=0$。求下界时可以丢掉，剩下的式子不再含未知的法向 $nu$。]
#src[TestField.lean 中的 probe，Variation.lean 中的 test。薄膜直觉不在 Lean 验证范围内。]
#v(1fr)
#hand[直觉 1 分钟，径向场 2 分钟，修补 2 分钟][先只写 $r f s^2 xi$，问听众哪一项符号不定，再补上第二项。#strong[过渡]　式子里只剩 $f$、$s$、$xi$，下面把它认成半径的导数。]
#set par(leading:1.0em)

#part[49–54 分钟][12　把散度改写成半径的导数][课堂核心计算之二]
#set par(leading:.74em)
#show math.equation.where(block:true):set block(above:5.5pt,below:5.5pt)
让半径 $t$ 动起来，证明从小球到大球，平均值几乎不减。记 $G(t)=integral f s^2 dif mu$，$alpha=c/r^m$，积分在 $Bc _(r)(x)$ 上。平面上面积贡献 $t^m$，$s^2$ 贡献 $t^4$，故用 $alpha G(t)/t^(m+4)$ 与平面平均比较。
因 $partial_t (s^2)=t s$，有 $t G'(t)=integral f t^2 s dif mu$，导数有界且测度有限，可以在积分内求导。在 $s>0$ 处 $4abs(xi)^2=t^2-4s$，代入上一段并丢掉非负项，
$ (m+4)G(t)-t G'(t)<=integral Div_P X dif mu<=Lambda integral norm(X)dif mu. $
#sub[右端有多大]
在 $supp X$ 内有 $abs(xi)<=t/2$、$s<=t^2/4$，外面 $X=0$。还需 $0<=f<=2$，故只在 $supp X inter supp mu$ 上对 $mu$ 几乎处处的点估计。代入两项得
$ norm(X)<=r(t^5/16+(norm(b)t^6)/384)<=r(1+norm(b))t^5. $
此后还取 $2r<r_0$ 且 $Bc _(2r)(x) subset A$。附录 K.2 给出只依赖维数的 $M>=1$，使 $alpha mu(Bc _(r t/2)(z))<=M t^m$（$0<t<=1$）、$alpha mu(Bc _(r)(x))<=M$。设 $D=M Lambda r (1+norm(b))$，则 $alpha((m+4)G-t G')<=D t^(m+5)$。除以 $t^(m+5)$，左边恰是 $-(alpha G\/t^(m+4))'$，故
$ dd/(dd t) ((alpha G(t))/t^(m+4)+D t)>=0. $
#sub[从 $t arrow.b 0$ 比到 $t=1$]
$s^2=t^4 K_0((y-z)/(r t))$。在约化点 $z$，核的支撑缩至 $z$，$f$ 连续。#strong[第 09 段给出核质量趋于一]，所以下端点是 $f(z)$。比较两端得到
#cue[带误差平均值][$ f(z)<=alpha integral f(y)K_(p)(u)dif mu(y)+M Lambda r(1+norm(b)). $]
先对 $mu$ 几乎处处的 $z$ 成立，再由连续性和支撑内的稠密性推至所有 $abs(p)<=1/4$ 的边界点。
#sub[直觉　竖直放大以后，外力还剩多少？]
仅作类比。设缩放后局部为光滑图 $e H$，$H$ 的一、二阶导数一致有界。紧支变分 $±lambda eta$ 扫过体积 $abs(lambda) integral abs(eta)$。由几乎极小性，对面积求导、分部积分并用 $eta$ 的任意性，
$ abs(Div ((e nabla H)/sqrt(1+e^2 abs(nabla H)^2)))<=Lambda r, quad "展开后除以" e, quad abs(Delta H)<=(Lambda r)/e+O(e^2). $
根式的倒数为 $1+O(e^2)$，其梯度为 $O(e^2)$。若 $e -> 0$、$Lambda r\/e -> 0$ 且 $H$ 局部 $C^2$ 收敛，极限就调和。实际证明无须这一收敛。
#src[Radial.lean　·　Balance.lean　·　Seed.lean。端点与连续性见附录 K，直觉部分无 Lean 对应。]
#v(1fr)
#hand[幂次 2 分钟，端点 2 分钟，外力直觉 1 分钟][让听众检查 $m+4$ 的来历，再圈出 $Lambda r\/e$。#strong[过渡]　得到的只是单向不等式，且要求 $f>=0$。高度有正有负，怎么办？]
#set par(leading:1.0em)

#part[54–58 分钟][13　为什么要对 $1+h$ 和 $1-h$ 各用一次？][课堂核心计算之三]
#set par(leading:.78em)
#show math.equation.where(block:true):set block(above:8pt,below:8pt)
设 $x in Sigma$，$2r<r_0$，$Bc _(2r)(x) subset A$，$Bc _(r)(x)$ 内有方向 $v$、参数 $e>0$ 的有向薄层。边界高度至多 $e r$，所以把高度除以 $e r$，看清薄层内部的起伏。令 $u=(y-x)/r$，以下积分均在此闭球上，
$ h(y)=(v dot u)/e, quad A(p)=alpha integral K_(p)(u)dif mu,
   quad B(p)=alpha integral h(y) K_(p)(u)dif mu. $
以 $p=(z-x)/r$ 为核中心。$A$ 量面积，$B$ 是带符号的高度积分，未除以 $A$。
#pic("heights",w:66%)[橙点为中心。水平位置不动，同一条竖虚线上仍可能有几个边界点。]
目标是 $h(z)$ 与 $B(p)$ 很接近。上一段不能直接用于 $h$，因为它要求函数非负，而且只给上界。球内边界点满足 $abs(h)<=1$，所以 $1+h$ 与 $1-h$ 都在 $0$ 与 $2$ 之间。前者从上方管住 $h(z)$，后者从下方管住。两次的斜率是 $b=± v\/e$。若 $M Lambda r(1+1/e)<=tau$，则对 $z in partial E$、$abs(p)<=1/4$，由带误差平均值有
$ 1+h(z)&<=A(p)+B(p)+tau, \
  1-h(z)&<=A(p)-B(p)+tau. $
#sub[加上去的一，要靠准确的面积消掉]
移项，第一行给出 $h(z)-B(p)<=A(p)-1+tau$，第二行给出 $B(p)-h(z)<=A(p)-1+tau$。预先按第 09 段取 $e<=1/(5N)$，则 $A(p)<=1+tau$，于是
#cue[全场最值得保留的一行][$ abs(h(z)-B(p))<=2 tau, quad abs(B(0))<=2 tau. $
第二式在 $z=x$ 使用第一式，因为 $x in Sigma$ 且 $h(x)=0$。]
若只知道 $A(p)<=2$，误差只能压到 $1+tau$，无法保证误差足够小。这是第二次用到第 09 段。例如 $tau=0.01$、$A(p)=1.008$、$B(p)=0.30$ 时，$abs(h(z)-0.30)<=0.018$。
#sub[直觉　理想情形是一个等式]
在理想的 $m$ 维平面上，若 $H$ 在单位球内调和，$abs(p)<=1/4$，则每个以 $p$ 为心、半径小于 $1/2$ 的球面上 $H$ 的平均都是 $H(p)$。按径向核加权，$c integral_(B_(1/2)(p)) H(u) K_(p)(u) dif u=H(p)$。真实边界上，$B(p)$ 顶替左端，$h(z)$ 顶替右端，等号换成误差 $2tau$。
#src[Mean.lean　·　Means.cancel]
#v(1fr)
#hand[归一化 1 分钟，双符号 2 分钟，直觉 1 分钟][停几秒，让大家亲手移项。把 $A(p)-1$ 圈起来，连一条箭头回到第 09 段。#strong[过渡]　还没有单值图像，却有了 $B(p)$。移动中心时，哪个量可以求导？]
#set par(leading:1.0em)

#set text(size:13pt)
#part[58–62 分钟][14　没有图像，怎样读出斜率？][有限尺度线性近似]
#set par(leading:.8em)
#show math.equation.where(block:true):set block(above:8pt,below:8pt)
要找更贴合的平面，就要找一个线性函数来近似高度。我们已有 $abs(h(z)-B(p))<=2tau$。在 $B(p)$ 里，积分区域、$mu$ 和 $h$ 全都固定，只有已知的核随 $p$ 移动。
#pic("kernel",w:55%)[一维截面。左为中心核，右为移动后的核。两端的斜率都为零。]
#sub[一个实数不等式，再积分]
设 $g_(0)(t)=(t_+)^2$，$g'_(0)(t)=2t_+$ 的 Lipschitz 常数为二。对实数 $k,l$，沿 $k+s(l-k)$ 积分，一阶余项至多为 $integral_0^1 2s abs(l-k)^2 dif s$，故
$ abs(g_0 (l)-g_0 (k)-2k_(+) (l-k))<=abs(l-k)^2. $
取 $k=1/4-abs(u)^2$、$l=1/4-abs(u-p)^2$，则 $l-k=2p dot u-abs(p)^2$，当 $abs(u),abs(p)<=1$ 时 $abs(l-k)<=3abs(p)$。所以
$ abs(K_(p)(u)-K_0(u)-p dot 4k_+ u)<=9abs(p)^2+2k_+ abs(p)^2<=10abs(p)^2. $
乘以 $h$ 再在 $Bc _(r)(x)$ 上积分。令 $b_(star)=alpha integral h(y)4(1/4-abs(u)^2)_+ u dif mu(y)$。对余项先取绝对值再积分。向量核模长至多一，$abs(h)<=1$，故 $norm(b_(star))<=M$，且
$ abs(B(p)-B(0)-p dot b_(star))<=10M abs(p)^2. $
对 $z in partial E$、$abs(p)<=a<=1/4$，依次加上 $abs(h(z)-B(p))$、$abs(B(0))$ 和上述余项，得到
#cue[线性近似][$ abs(h(z)-p dot b_(star))<=2tau+2tau+10M a^2=4 tau+10M a^2. $]
#sub[直觉　与调和函数的 Taylor 展开逐项对照]
#block(above:6pt,below:6pt)[#set text(size:11.5pt)
#table(columns:(39%,61%),inset:(x:6pt,y:4pt),stroke:none,fill:(i,j)=>if j==0 {ink} else if calc.odd(j){rgb("#edf5f4")},
 ..("理想模型（仅供理解）","真实证明").map(t=>text(fill:white,font:sans,size:10pt)[#t]),
 [调和高度 $H(p)$，$abs(H)<=1$],[边界高度 $h(z)$，同一竖线可能穿过多点],
 [平均值等式],[$abs(h(z)-B(p))<=2tau$],
 [切平面斜率 $nabla H(0)$],[核的一阶系数 $b_star$],
 [内部估计给余项 $C abs(p)^2$],[核的余项 $10M abs(p)^2$])]
$h$ 是仿射坐标，对 $u$ 和 $y$ 的梯度分别为 $v\/e$、$v\/(e r)$。它们只记录了量高度的方向。底面上的图像函数 $g$ 是否存在，要到第 18 段才知道。
#src[Kernel.lean　·　Mean.lean 验证固定尺度的核展开，不假设边界是图，也未验证调和极限。]
#v(1fr)
#hand[标量余项 2 分钟，积分 1 分钟，对照 1 分钟][$2tau+2tau+10M a^2$ 用三种颜色写。#strong[过渡]　高度几乎等于 $p dot b_star$，也就是边界几乎贴着一张斜平面。转过去就好。]
#set par(leading:1.0em)

#set par(leading:.86em)
#show math.equation.where(block:true):set block(above:9pt,below:9pt)
#part[62–66 分钟][15　旋转平面，让相对厚度也缩小][平坦性改善]
目标是把 $(r,e)$ 变成 $(a r,e q)$，$q=a^gamma$。只缩小球，旧界 $e r$ 除以新半径 $a r$ 得 $e\/a$，相对厚度的上界反而变大。我们还得转动平面。
#pic("rotate",w:66%)[左侧参照方向水平，右侧沿一阶项调整方向。橙色虚线表示新的容许范围。]
#sub[一阶系数怎样决定新法向？]
$h(z)=v dot p\/e$，所以 $h(z)-p dot b_star=(v-e b_star) dot p\/e$。高度贴近线性函数，等于说边界贴近#strong[与 $w=v-e b_(star)$ 垂直]的平面。把上一段乘回 $e r$，
$ abs(w dot (z-x))<=e r (4tau+10M a^2) quad (z in partial E inter Bc _(a r)(x)). $
#sub[为什么换平面后会变薄]
核的余项除以 $a$ 后还剩一个 $a$。因 $0<gamma<1/2$，$a\/q=a^(1-gamma) -> 0$。先选 $0<a<1/4$ 使 $40M a<=q$，再取 $tau=q a\/16$，于是 $4tau$ 与 $10M a^2$ 各不超过 $q a\/4$，
$ abs(w dot (z-x))<=(e q) (a r)\/2. $
预先要求 $e M<=1/2$，则 $w dot v>=1/2$，$norm(w)>=1/2$。取 $v'=w/norm(w)$，上界至多加倍，恰为 $(e q)(a r)$。
#sub[还要确认哪一侧是水]
目前只约束了边界的位置。再要求 $e<a$，由旧薄层，$x+a r v$ 在空气中，$x-a r v$ 在水中。它们的新高度满足 $w dot (a r v)>=a r\/2>e q a r\/2$，另一点同理，所以分别落在新窄带的上方与下方。$Bc _(a r)(x)$ 在窄带上方的部分是凸球冠，不含边界点。若其中有水，向 $x+a r v$ 连线必遇边界，矛盾。下方交换水和空气即可。球冠内的点都不在边界上，故相反相的闭包也被排除。
#cue[平坦性改善][在上述条件下，$Bc _(r)(x)$ 内的有向薄层 $(r,e,v)$ 产生 $Bc _(a r)(x)$ 内的有向薄层 $(a r,e q,v')$。]
#note[沿用第 13 段的球与薄层条件。还需 $e$ 足够小且 $M Lambda r(1+1/e)<=tau$。附录 L 逐项核查常数。]
#v(1fr)
#hand[取参数 1 分钟，旋转 2 分钟，判别相位 1 分钟][画出 $v$ 和倾斜的 $w$，标上下两个探针。#strong[过渡]　输出与输入形式相同，所以可以再来一次。但误差条件能一直满足吗？在每个中心都能做吗？]

#part[66–70 分钟][16　为什么每个中心都要迭代？][统一起步　/　方向极限]
两条抛物线 $y=± x^2$ 在原点共用一条切线，旁边却有两层。可见单点趋平不够。我们要在附近#strong[每个]边界点以同样的速度改善。还不知道这些点是否约化，就让它们共用约化点 $x$ 的薄层。
#set par(leading:.8em)
#sub[参数按这个次序选]
设 $x in Sigma_"reg"$，$v=nu_(E)(x)$。先固定 $gamma,M,a$ 和 $q=a^gamma$、$tau=q a\/16$，令
$ T=4(1/a+1), quad D=T/(1-q), quad Z=2D+8+2/a, quad delta=min(1,tau/(2M)). $
再取 $e>0$ 满足前面所有条件及 $e<=1/8$、$Z e<=1/4$。#strong[最后]选 $R>0$，使 $4R<r_0$、$Bc _(4R)(x) subset A$，$Bc _(2R)(x)$ 上有方向 $v$、参数 $e\/4$ 的有向薄层，$Lambda R<=delta e$。它们都与 $y$ 无关。
#sub[共同起点]
设 $y in B_(R/2)(x) inter partial E$，有 $Bc _(R)(y)subset Bc _(2R)(x)$，$Bc _(2R)(y) subset A$。旧平面的偏差至多 $(e\/4)2R=e R\/2$，把它平移到过 $y$，至多再损失 $e R\/2$。所以每个 $y$ 都从 $(R,e,v)$ 起步。
#sub[误差条件不会失效]
令 $r_j=R a^j$，$e_j=e q^j$。因为 $a<=q$，
$ (Lambda r_j)/e_j=(Lambda R)/e (a/q)^j <= delta. $
于是 $M Lambda r_j (1+1/e_j)<=2M delta<=tau$。第 15 段可反复使用，在 $y$ 得到方向 $v_(j)(y)$，$v_(0)(y)=v$。
#sub[方向收敛]
下一段证明，同一球内的两个有向薄层，方向差至多是两厚度之和的四倍。把第 $j$ 个薄层限制到半径 $r_(j+1)$，参数变为 $e_j\/a$，故
$ norm(v_(j+1)(y)-v_(j)(y))<=4(e_j/a+e_(j+1))<=T e q^j. $
对每个 $k>j$ 求和，$norm(v_(k)(y)-v_(j)(y))<=T e q^j\/(1-q)=D e q^j$。故方向收敛到单位向量 $N(y)$。
#cue[每个中心都有极限方向][$ norm(N(y)-v_(j)(y))<=D e q^j. $ $N(y)$ 由薄层造出，目前只是候选法向，与 $nu$ 的关系到第 19 段才证明。]
#src[Identify.lean 中的 patch　·　Zoom.lean 中的 Step.track]
#v(1fr)
#hand[共同起点 2 分钟，几何级数 2 分钟][把 $r_j$、$e_j$、$Lambda r_j\/e_j$ 写成三列。半径与厚度逐行变小，误差比不增，$Lambda=0$ 时它恒为零。#strong[过渡]　方向比较还欠一个证明，现在来证。]

#set par(leading:.86em)
#part[70–75 分钟][17　两个对称探针，读出法向差][方向比较　/　弦的余项]
两个薄层若在同一片区域都正确描述了水和空气，方向就不能差太多。设 $r,e,d>0$，$norm(v)=norm(w)=1$，$Bc _(r)(y)$、$Bc _(r)(z)$ 内有向薄层分别为 $(v,e)$、$(w,d)$，$abs(y-z)<=r\/2$。我们证明
$ norm(v-w)<=4(e+d). $
反设 $l=norm(v-w)>4(e+d)$。找一点，让它在第一幅图里很高，在第二幅里很低。沿差的方向走最有效，取 $u=(r(v-w))/(2l)$，则 $norm(u)=r\/2$，$y±u$ 同在两球内，且
$ v dot u=r l\/4>e r, quad w dot u=-r l\/4. $
由第一个薄层，$y+u$ 在空气中，$y-u$ 在水中。第二个薄层对这两点说
$ w dot (y-z)-r l\/4>=-d r, quad w dot (y-z)+r l\/4<=d r. $
因 $r l\/4>d r$，第一式要求 $w dot (y-z)>0$，第二式要求它为负，矛盾。

两张平面中心不同，偏移 $w dot (y-z)$ 未知，用一对相反的探针就能把它消掉。
#sub[从离散尺度转成任意两点]
设 $y,z in B_(R/2)(x) inter partial E$，$rho=abs(y-z)$，$0<rho<=R\/2$。想比较 $N(y)$ 与 $N(z)$，就选与两点距离相当的尺度，取 $j$ 使 $r_(j+1)\/2<rho<=r_j\/2$。两个第 $j$ 层的方向差至多 $4(e_j+e_j)$，两个极限尾项各至多 $D e q^j$，相加得
$ norm(N(y)-N(z)) <= (2D+8)e q^j. $
又因 $z$ 位于 $y$ 的第 $j$ 个薄层中，且 $r_j<2rho\/a$，
$ abs(N(y) dot (z-y)) <=D e q^j rho + e q^j r_j <=(D+2/a)e q^j rho. $
尺度与距离相当，故 $q^j=(r_j\/R)^gamma<=(2rho\/(a R))^gamma$。取 $C=Z e(2/(a R))^gamma$，
#cue[留作下一页的两条估计][$ norm(N(y)-N(z))<=C rho^gamma, quad abs(N(y)dot (z-y))<=C rho^(1+gamma). $
又因 $q^j<=1$、$Z e<=1/4$，第二式左端也至多是 $rho\/4$。]
第一条说候选法向变化不快。第二条说弦 $z-y$ 几乎与 $N(y)$ 垂直，也就是边界贴着切平面，误差比距离高 $gamma$ 阶。
#src[Slab.compare　·　Track.pair　·　field_of_tracks]
#v(1fr)
#hand[对称探针 2 分钟，选尺度 1 分钟，弦余项 2 分钟][在两球重叠处放一对相反的探针。#strong[过渡]　切平面和余项都有了，看上去就是可微函数。只差一件事，我们还没有函数。]

#set par(leading:.84em)
#part[75–79 分钟][18　怎样把点集写成一张可微的图？][单射、满射与导数]
在足够小的圆柱内，我们要让每条竖线恰好穿过一次界面。我们分开证明“至多一个”和“至少一个”。取 $x$ 为原点，把 $v^perp$ 认作 $RR^m$，$pi$ 为向它的正交投影。
#sub[至多一个，因为弦不能太陡]
取 $y,z in B_(R/4)(x) inter partial E$，于是 $rho=abs(y-z)<R\/2$。第 16 段取 $j=0$ 给出 $norm(N(y)-v)<=D e<=1/4$，再用 $abs(N(y)dot (z-y))<=rho\/4$，
$ abs(v dot (z-y))<=rho/4+rho/4=rho/2, quad rho<=2abs(pi z-pi y). $
第二式来自勾股定理。投影相同就有 $rho=0$。
#pic("projection",w:62%)[橙点是边界上的点，青点是其投影。要从“至多一个”再得到“至少一个”。]
#sub[至少一个，因为上面是空气，下面是水]
取水平向量 $u$，$abs(u)<R\/16$。竖直线段 $x+u+t v$，$abs(t)<=R\/8$，全在 $B_(R/4)(x)$ 内。初始薄层的上下偏差至多 $e R\/2<=R\/16$，故线段两端分属空气与水，由连通性，中间必有边界点。所以在开圆盘 ${abs(p)<R\/16}$ 上，边界高度是单值函数 $g$。写 $y=p+g(p)v$，$z=q+g(q)v$。图像片取 $B_(R/4)(x)$ 内投影落在圆盘中的边界点，它是 $x$ 在 $Sigma$ 中的相对开邻域。
#sub[现在才可以求导]
令 $N_H=pi N$ 为水平分量，$N_V=N dot v>=1/2$ 为竖直分量。由 $N(y)dot (z-y)=N_(H)(y)dot (q-p)+N_(V)(y)(g(q)-g(p))$，把弦估计除以 $N_(V)(y)$，
$ abs(g(q)-g(p)+(N_(H)(y))/(N_(V)(y)) dot (q-p))<=2C(2abs(q-p))^(1+gamma). $
除以 $abs(q-p)$ 后右边趋零，这正是导数的定义，$nabla g(p)=-(N_(H)(y))/(N_(V)(y))$。分母有正下界，两点的分式相减至多为 $6norm(N(y)-N(z))$，所以梯度是 $gamma$-Hölder 连续的。结论一成立。
#src[Projection.lean　·　Frame.lean　·　Graph.lean。先从投影得到函数，再从余项得到可微性。]
#v(1fr)
#hand[投影 2 分钟，微分 2 分钟][问大家，只知道竖线上至多一个点会缺什么？等听众说出“可能有洞”，再用竖线连接水和空气。#strong[过渡]　图有了，但 $N$ 是薄层造的，定理说的约化却由 $nu$ 定义。]

#part[79–83 分钟][19　附近每个点都约化吗？][法向识别　/　奇异集零测]
#set par(leading:.8em)
还欠两条结论。约化由 $nu$ 的平均值定义，而 $nu$ 只在几乎处处有意义。所以先在几乎处处证明 $N=nu$，再借 $N$ 的连续性推到每一点。
#sub[先在几乎处处识别]
在 $B_(R/2)(x)$ 内，$mu$ 几乎每个边界点 $z$ 都约化，法向为 $nu(z)$。对这样的 $z$ 可用第 08 段，任给 $d>0$，充分大的 $j$ 对应的球 $Bc _(r_j)(z)$ 内有薄层 $(nu(z),d)$。它与迭代薄层同心同半径，第 17 段给出
$ norm(v_(j)(z)-nu(z))<=4(e q^j+d). $
先令 $j -> infinity$，再令 $d arrow.b 0$，得 $N(z)=nu(z)$。
#sub[再推到每一个点]
任取 $B_(R/2)(x)$ 内的边界点 $y$。对充分小的 $s>0$，$B_(s)(y)$ 有正周长且仍在起步片内。带下标的 $N_(s)(y)$ 是第 04 段的平均法向，无下标的 $N$ 是候选法向。平均时几乎处处可把 $nu$ 换成 $N$，
$ norm(N_(s)(y)-N(y)) <= 1/(mu(B_(s)(y))) integral_(B_(s)(y)) norm(N(z)-N(y))dif mu(z) <= C s^gamma -> 0. $
$N(y)$ 是单位向量，所以 $y$ 约化。这就是结论二，没有例外点。
#sub[最后把周长零测转成面积零测]
记 $S=Sigma without Sigma_"reg"$，由第 04 段 $mu(S)=0$。但 $mu$ 是抽象的周长测度，不能直接断言 $HH^(m)(S)=0$。沟通两者的是第 06 段的下界，边界点周围的小球必有不少于 $c r^m$ 的周长。先只看 $S$ 在某个紧集 $J subset A$ 中的部分，取含 $J$ 的工作开集，闭包紧含于 $A$，$mu$ 在其上有限且外正则。给定 $epsilon,delta>0$，
- 在工作开集内取开集 $O supset S inter J$，使 $mu(O)<epsilon$，于是 $O subset A$。
- 对每点取以它为心的开球，闭包在 $O$ 内，半径小于 $min(delta,r_0)$。
- 由五倍球覆盖引理，选出两两不交的可数个球 $B_i$，半径 $r_i$，五倍球覆盖 $S inter J$。
对半径 $r_i\/2$ 的同心闭球用下界，$C'$ 不依赖 $epsilon,delta$，
$ sum_i (10r_i)^m <= C' sum_i mu(B_i) <= C' mu(O)<C' epsilon. $
五倍球的直径为 $10r_i<10delta$。令 $delta,epsilon$ 趋零，得 $HH^(m)(S inter J)=0$。可数个紧集穷尽 $A$，结论三成立。
#src[Identify　·　Transfer　·　Global218。Lean 的密度下界取自 Balance.lower，此处用第 06 段，两者均不预设 $HH^(m)(S)=0$。]
#v(1fr)
#hand[法向识别 2 分钟，覆盖 2 分钟][在定理三条结论旁逐项打勾。#strong[过渡]　证明结束。回到第一张水滴图，看看每一步各做了什么。]

#set par(leading:.95em)
#show math.equation.where(block:true):set block(above:12pt,below:12pt)
#part[83–85 分钟][20　回到第一张水滴图][回顾　/　三个层次]
#pic("drop",w:76%)[水滴轮廓只是示意。观察窗不断缩小，切平面随中心以可控制的速度转动。]
尖角站不住，因为剪掉它省下 $r$ 级的边长，只付出 $r^2$ 级的代价。整个证明把这一个事实用到了底，体积误差的相对大小始终是 $Lambda r$。
#sub[第一层　为什么有平面]
约化点的法向在平均意义下整齐。在边界点周围，两相都占固定的最低比例，若水悬在空气上方，反常点对就太多，与法向整齐矛盾。于是边界夹进薄层。再与半空间互相替换，得到接近一张平面的加权面积。
#sub[第二层　为什么越看越平]
测试场给出平均值不等式。对 $1+h$ 和 $1-h$ 各用一次，每点的高度贴近周围的加权平均。加权积分对中心有一阶展开，一阶部分用转动平面吸收，剩下的二阶部分在小球里更小。理想薄膜的调和函数告诉我们该往哪里找，严格证明始终停在有限尺度。
#sub[第三层　为什么是一张图]
附近所有中心从同一个薄层起步，以同样的速度改善。比较它们的平面，得到法向差和弦余项，于是投影一一对应，高度可以求导。最后回到测度，确认整片图像都约化。
#cue[结束语][水滴表面可以弯曲。但在约化点附近，它在半径 $r$ 的窗口里偏离切平面至多 $C r^(1+gamma)$，比窗口本身多衰减一个 $r^gamma$。放大越多，看上去越平，这就是我们今天证明的光滑程度。]
#v(1fr)
#hand[复盘 1 分钟，结语 1 分钟][重新画出开头那一段水面，在同一点画三个越来越小的观察窗，每次放大到同样大小，让听众看到相对厚度在变小。]

#set par(leading:.84em)
#show math.equation.where(block:true):set block(above:8pt,below:8pt)
#part[85–90 分钟][21　五个可能被问到的问题][问答　/　每题约一分钟]
#pic("pairs",w:62%)[左图为反向跨相点对。右图为两张平行平面，全间距为 $e$，各赋一半重数。]
#sub[一、只有趋平和曲率很小，为什么还不够？]
在高度 $0$ 和 $e$ 各放一张平面，各赋 $1/2$ 重数。曲率为零，$e$ 小时很平。以零高平面上的点为心，球内质量是
$ 1/2 abs(D_rho)+1/2 abs(D_(sqrt((rho^2-e^2)_+))), $
$D_rho$ 是半径 $rho$ 的 $m$ 维圆盘，$D_0$ 面积为零。它从不超过一张平面的质量，看起来像“只有一层”。但 $rho<e$ 时球碰不到第二张平面，只剩第一项，所以固定 $e$ 令 $rho arrow.b 0$，密度是 $1/2$。平均值不等式的左端点随之变成 $f(z)\/2$，消元失败，归一化高度始终分成 $0$ 和 $1$ 两层。反过来固定 $rho$ 令 $e -> 0$，质量比趋于一。此例针对一般测度。
#sub[二、为什么不能直接说高度是调和函数？]
比较式允许体积误差，高度除以 $e$ 后误差含 $Lambda r\/e$，第 16 段专门控制它。要谈调和极限，还须证明高度收敛。在无外力、固定体积的光滑模型中，用 $kappa$ 表示带符号的压力与表面张力之比，第 12 段左边绝对值内的非线性散度等于 $kappa r$。在该段导数界下，$Delta H=kappa r\/e+O(e^2)$。若 $e -> 0$、$kappa r\/e -> c_1$ 且 $H$ 局部 $C^2$ 收敛，极限的拉普拉斯算子值为 $c_1$，仅 $c_1=0$ 时调和。我们的证明绕开了这个极限，Lean 也没有验证它。
#sub[三、这里有没有偷偷用了结构定理？]
没有。附录 A、B 只造出作为分布表示的 $nu,mu$。薄层与加权单位密度在第 08、09 段推出，几何法向到第 19 段才识别。
#sub[四、为什么取 $gamma<1/2$？]
这是题目要求的范围，代码选尺度时用到 $a^(1-2gamma) -> 0$。我们没有声称 $1/2$ 是最优指数。
#sub[五、固定体积的水滴一定符合假设吗？]
还要检查局部修改能在远处补偿体积，且代价至多是体积差的常数倍，这时一般 $Lambda!=0$。接触线不在本题范围。零测也不等于没有坏点。
#v(1fr)
#hand[开放提问 5 分钟][优先回答现场的问题。若无人提问，请大家算右图中密度的小半径极限，再说明它怎样破坏第 13 段的消元。]

#set text(size:13.3pt)
#set par(leading:1.0em)
#show math.equation.where(block:true):set block(above:11pt,below:11pt)
#part[附录 A　·　回看第 04 段][从散度上界构造测度和单位法向][紧集上的表示引理]
第 04 段从“上确界有限”直接写出了测度 $mu$ 和法向 $nu$。上确界只是一个数，测度从哪里来？办法分两步。先用一个正测度统一控制各个方向的通量，再在 $L^2$ 中用内积把通量写成向量场。附录 F 还要用一次，所以写成抽象引理。

设 $K$ 是紧集，$cal(V)$ 是测试场的实向量空间，每个场在 $K$ 上的限制连续，$T$ 是其上的线性泛函。假设
$ T(X)<=C max_(y in K) norm(X(y)), quad C>=0. $
若 $K$ 为空约定右端为零，此时 $T=0$，取零测度即可。设 $K!=emptyset$。要构造一个承载在 $K$ 上的有限正测度 $rho$ 和单位极向量 $zeta$，使 $rho(K)<=C$ 且 $T(X)=integral X dot zeta dd rho$。
#sub[一、先让一个正测度控制所有方向]
设 $i X=X|_K$。若两个场在 $K$ 上相同，它们的差与负差代入上界均不超过零，故 $T$ 只依赖限制 $i X$。第二个变量 $g$ 是为了记录“模长的预算”，正测度将从它身上读出。在 $C(K;RR^n)times C(K;RR)$ 上定义次线性函数
$ p(Y,g)=C norm((norm(Y)+g)_+)_infinity. $
逐点不等式 $(a+b)_+<=a_+ + b_+$ 与三角不等式给出次可加性，正齐次性直接成立。由 Hahn–Banach，将 $(i X,0)mapsto T(X)$ 延拓为线性 $G<=p$。若 $g>=0$，则 $G(0,-g)<=p(0,-g)=0$，所以 $ell(g)=G(0,g)$ 是正泛函，且 $ell(1)<=p(0,1)=C$。由 Riesz–Markov–Kakutani 表示，存在正测度 $lambda$ 使 $ell(g)=integral g dd lambda$，于是 $lambda(K)<=C$。再代入 $(±Y,-norm(Y))$，此处 $p=0$，得到
$ abs(G(Y,0))<=integral norm(Y)dd lambda<=sqrt(lambda(K)) norm(Y)_(L^2(lambda)). $
#sub[二、把线性泛函变成向量]
现在 $lambda$ 已控制住泛函，可以换到 Hilbert 空间。上式说它是 $L^2(lambda;RR^n)$ 子空间上的有界泛函。再用 Hahn–Banach 与 Hilbert 空间 Riesz 表示，得到 $W$，使 $G(Y,0)=integral Y dot W dd lambda$，$norm(W)_2<=sqrt(lambda(K))$。令
$ dd rho=norm(W)dd lambda, quad zeta=W/norm(W) quad (W!=0). $
取 $W$ 的 Borel 代表，在 $W=0$ 处把 $zeta$ 取成一个固定单位向量，这个集合的 $rho$ 测度为零。由 Cauchy–Schwarz，$rho(K)<=sqrt(lambda(K))norm(W)_2<=lambda(K)<=C$。把测度沿包含映射送回环境空间，就得所需结论。
#v(1fr)
#src[Dominate　·　ScalarMass　·　LocalDual　·　LocalPolar。此处显式使用了三个泛函分析表示或延拓定理。]

#part[附录 B　·　回看第 04 段][表示测度为什么恰好等于周长？][从测试场上确界出发]
附录 A 造出了测度，但只知道总质量不超过上界。后面要拿 $mu(B)$ 当面积作比较，必须确认它在每个开集上#strong[恰好]等于周长。容易的一边是通量不超过质量。难的一边要让测试场顺着 $nu$ 吹，而 $nu$ 仅可测，只能用光滑场逼近。

取 $U$ 开，$K=overline(U)$ 紧且 $K subset A$。对所有支撑包含于 $K$ 的紧支 $C^1$ 场，令 $T(X)=integral_E Div X dd x$。按第 04 段的上确界定义，测试场除以自身最大模长即可得到附录 A 的界，$C=P(E;K)<infinity$。这里紧集周长表示对支撑包含在 $K$ 内的场取上确界。它不超过 $K$ 在 $A$ 内一个紧包含开邻域上的周长，故有限。
#sub[先证明容易的一边]
附录 A 给出 $mu,nu$。对支撑紧包含于 $U$ 的场，$T(X)=integral X dot nu dd mu$，$norm(nu)=1$ 几乎处处。对开集 $V subset U$ 和模长不超过一的允许测试场，有 $T(X)<=mu(V)$，故 $P(E;V)<=mu(V)$。
#sub[再逼近外法向，回收全部质量]
要造一个模长不超过一的光滑场，使它在大部分质量上接近 $nu$。依次截断、逼近、压回单位球、磨光。令 $f=bold(1)_V nu$。任给 $epsilon>0$，由有限 Borel 测度的正则性取紧集 $J subset V$，使 $mu(V without J)<epsilon$，再取 $0<=chi<=1$ 的紧支光滑截断，支撑在 $V$ 内且在 $J$ 上等于一。取连续紧支的 $g$ 使 $integral norm(f-g)dd mu<epsilon$。这一稠密性可先用有限值简单函数逼近，再对每个指标集取紧集与开集夹逼，最后用连续截断替换指标函数。
令 $p=g/max(1,norm(g))$。因 $norm(f)<=1$，有 $norm(g-p)=(norm(g)-1)_+<=norm(g-f)$，故 $integral norm(f-p)dd mu<2epsilon$。用非负光滑单位卷积核将 $p$ 一致逼近到误差 $delta>0$ 内，得 $s$。令 $q=s/(1+delta)$，则 $norm(q)<=1$，$norm(q-p)<=2delta$。取 $X=chi q$。由 $1-chi q dot nu<=1-chi+norm(nu-q)$，在 $V$ 上积分，
$ mu(V)-T(X)<=epsilon+2epsilon+2delta mu(V). $
局部构造的 $mu$ 有限。令两误差趋零得 $mu(V)<=P(E;V)$，故相等。对竞争集已有表示时，完全相同的证明适用于其测度有限的内球。因此上确界形式的比较可用于我们构造的每一个竞争集。
#sub[为什么没有额外假定测度在整个空间有限]
这里只对一个固定的小开集 $U$ 工作，$P(E;K)$ 给出所需的有限上界。球面上的额外质量不影响内部开集上的等式。凡要向外移动一步，就先取更大的紧包含邻域并重新构造，下一页证明这不会改变答案。
#v(1fr)
#src[SupPerimeter.lean　·　represents_of_sup、smooth_approx、supPerimeter_eq]

#part[附录 C　·　回看第 04、19 段][邻域不同，为什么算出同一个法向？][局部到整体]
测度是在每个小开集上分别造的。若两次构造给出不同的平均法向，“$x$ 约化”就没有意义。关键在于两次构造面对同一个 $E$，体积积分 $integral_E Div X dd x$ 只有一个值。

设 $E$ 在两个开邻域内有表示 $(mu,nu)$ 和 $(sigma,eta)$。取闭球 $Bc _(r)(x)$ 包含在交集中。附录 B 已给出
$ mu(B_(r)(x))=P(E;B_(r)(x))=sigma(B_(r)(x)). $
要比较分子，固定任意向量 $w$，取 $a_j in C_c^infinity (B_(r)(x))$，值在零和一之间，在 $Bc _(r-d_j)(x)$ 上为一，$0<d_j<r$，$d_j arrow.b 0$。场 $a_j w$ 在两个开邻域内都是允许的测试场，对它写两次通量公式，
$ integral a_j w dot nu dd mu = integral_E Div(a_j w)dd x
 =integral a_j w dot eta dd sigma. $
$abs(a_j w dot nu)<=norm(w)$，且 $Bc _(r)(x)$ 的质量有限。由控制收敛，两个外端分别趋于开球上的通量。因 $w$ 任意，向量积分相等，结合分母相等得到球平均相等。无须假定球面周长为零。
#sub[开球、闭球与支撑]
对非零质量的闭球，用半径从上方逼近的开球递减到它。对开球，用半径从下方逼近的闭球递增到它。分子和分母都分别收敛。若一种球的平均对所有充分小的半径都在 $v$ 的 $epsilon$ 邻域内，另一种球的平均就在相同半径界内落入闭 $epsilon$ 邻域。这证明两种定义的单位极限等价。
若某个小球测度为零，所有更小球的平均按零定义，只能趋于零。因此单位极限自动蕴含支撑条件。标准边界代表条件要求在 $A$ 内，这个支撑与拓扑边界一致。
#sub[如何在整个开集上陈述]
每个 $x in A$ 都有一个闭包紧包含在 $A$ 内的球邻域。用任一局部表示在充分小的球上定义平均，由刚证的等式可知小半径极限唯一。局部图像在缩小邻域后也是 $A inter partial E$ 的相对邻域图像。相对开性是局部性质；奇异集在每片零测，由欧氏空间的第二可数性选出可数子覆盖，故整体也零测。
#sub[这一页交给正文什么]
从此可以放心地说“$x$ 处的平均法向”，不必提它由哪个 $U$ 算出。第 19 段因此能在小片上证明结论，再拼成整个 $A$ 上的结论。
#v(1fr)
#src[LocalAgreement.lean　·　GlobalChart.lean　·　Global218.lean。这里不要求跨越开集边缘的球有有限周长。]

#part[附录 D　·　回看第 05 段][先拼接光滑权重，再估计接缝][拼接证明　1 / 3]
目标是第 05 段的拼接引理。直接沿 ${phi>t}$ 剪开，得到的集合可能连有限周长都没有保证。所以分三步走。本页用光滑权重 $a$ 作“软剪接”，算出代价。附录 E 让 $a$ 变陡，并对阈值平均。附录 F 选出一个阈值，得到真正的集合。

把 $K=supp phi subset B$ 固定，取包含 $Bc$ 的工作开集 $O$，$overline(O) subset A$ 紧。$mu,nu$ 在 $O$ 内表示 $E$，$sigma,eta$ 在 $O$ 内表示 $H$。若 $H$ 是全空间或空集就取零周长，全空间上紧支场的散度积分为零可按坐标积分证明。下面只需 $S=(E triangle H)inter K$。
#sub[用一个局部泛函保留外部周长]
对任意 $X in C_c^1(O;RR^n)$ 和光滑权重 $0<=a<=1$、$supp a subset K$，设
$ T_(a)(X)=integral_H a Div X dd x - integral_E a Div X dd x+integral_K X dot nu dd mu. $
若 $a$ 最终变成 $bold(1)_({phi>t})$，前两项正是新旧集合的散度积分之差。第三项加回旧集合在 $K$ 内的通量，因此 $T_a$ 只需描述新的内部通量。
#sub[逐项使用乘积法则]
$Div(a X)=a Div X+nabla a dot X$。对 $a X$ 分别用两相的 Gauss–Green 公式，整理得
$ T_(a)(X) &= integral_K a X dot eta dd sigma+integral_K (1-a)X dot nu dd mu \
 &quad +integral (chi_E-chi_H)nabla a dot X dd x. $
由于 $nabla a$ 在 $K$ 外为零，最后一项只在 $S$ 上有贡献。设 $b>=0$ 且 $norm(X)<=b$ 在 $K$ 上成立，由极向量为单位向量，有
$ T_(a)(X)<=b (mu(K)-integral_K a dd mu+integral_K a dd sigma+integral_S norm(nabla a)dd x). $
右端括号就是我们想控制的代价，完全不依赖于测试场的方向和导数。若对每个 $X$ 分别挑阈值，就得不到一个固定的集合。下一页要先估计括号本身对阈值的平均。
#cue[为什么在 $K$ 上算][在 $K^c$ 保留原测度，在 $K$ 用新测度。两者互不重叠；即使 $mu(partial K)>0$，也不会重复计费。]
#v(1fr)
#src[WeightedBV.lean　·　SourceBound.lean　·　PatchBound.lean]

#part[附录 E　·　回看第 05 段][让截断阈值从零走到一][拼接证明　2 / 3]
附录 D 的代价里有 $integral_S norm(nabla a)$。权重越陡，这一项越可能变大。救我们的是对阈值取平均。每个位置只在 $t$ 接近 $phi(y)$ 时处于陡坡上，平均下来接缝仅为 $L abs(S)$。

先把 $phi$ 在球外取零。若两点一个在球内、一个在球外，连线与球面交于 $z$，用 $phi(z)=0$ 和球内 Lipschitz 界即可知全局常数仍为 $L$。对 $d>0$，取非负、积分为一、支撑在半径 $d$ 闭球内的光滑核 $rho_d$。这里 $d$ 只是卷积尺度。令
$ u_d=phi ∗ rho_d-L d, quad phi-2L d<=u_d<=phi, quad norm(nabla u_d)<=L. $
前两个界来自对 $abs(phi(y-z)-phi(y))<=L d$ 积分。导数界先对卷积后的两点差取平均，再取差商极限即可。减去 $L d$ 的目的是让近似从下方靠近，在等值集也能确定极限。
#sub[沿阈值方向使用微积分基本定理]
取单调光滑函数 $theta$，在 $(-infinity,0]$ 上为零，在 $[1,infinity)$ 上为一。可用 $j(s)=exp(-1/s)$ 在 $s>0$ 上的零延拓，取 $theta(s)=j(s)/(j(s)+j(1-s))$。定义
$ a_(d,t)=theta((u_d-t)/d), quad k_(d,t)=1/d theta'((u_d-t)/d). $
$t>0$ 时，$a_(d,t)!=0$ 推出 $phi>=u_d>t>0$，所以支撑在 $K$ 内。链式法则给出 $norm(nabla a_(d,t))<=L k_(d,t)$。又 $k_(d,t)=-partial_t a_(d,t)>=0$，逐点有
$ integral_0^1 k_(d,t) dd t=a_(d,0)-a_(d,1)<=1. $
当 $t<=phi-(2L+1)d$ 时权重为一；当 $t>=phi$ 时为零。所以
$ phi-(2L+1)d<=integral_0^1 a_(d,t) dd t<=phi. $
#sub[交换两次积分]
把附录 D 右端括号中的梯度换成上界 $L k_(d,t)$，记为 $C_(d)(t)$。由 Fubini，并对带负号的 $mu$ 项使用上式的下界，
$ integral_0^1 C_(d)(t) dd t <= C_0+(2L+1) dot d dot mu(K), $
$ C_0=mu(K)-integral_K phi dd mu+integral_K phi dd sigma+L abs(S). $
$C_0$ 正是第 05 段承诺的代价，多出的误差随 $d$ 趋零。下一页从平均值中选出一个阈值。
#v(1fr)
#src[MollLip.lean　·　Level.lean　·　LayerCost.lean]

#part[附录 F　·　回看第 05 段][从平均代价选出一个真实竞争集][拼接证明　3 / 3]
平均代价已不超过 $C_0$ 加小误差，所以应有一个阈值不比它差。需要当心的是，阈值不能随卷积尺度变，也不能随测试场变，否则得不到一个固定的集合。Fatou 引理恰好解决这两点。

取 $d_j arrow.b 0$。因 $0<=a_(d_j,t)<=1$，有 $C_(d_j)(t)>=0$。Fatou 引理与上一页给出
$ integral_0^1 liminf_(j -> infinity) C_(d_j)(t) dd t
 <= liminf_(j -> infinity) integral_0^1 C_(d_j)(t) dd t <= C_0. $
存在 $t in (0,1)$ 使该下极限不超过 $C_0$。否则下极限与 $C_0$ 的差在 $(0,1)$ 上处处严格为正，其积分也严格为正，与上式矛盾。固定这个 $t$，以后绝不再随 $X$ 改变。
#sub[先取集合极限]
若 $phi(y)>t$，最终 $phi(y)-(2L+1)d_j>=t$，于是 $a_(d_j,t)(y)=1$。若 $phi(y)<=t$，所有权重都为零。因此在每一点，权重收敛到 $bold(1)_({phi>t})$。令
$ G=(H inter {phi>t}) union (E inter {phi<=t}). $
对任意固定的测试场，$abs(Div X)$ 可积，由控制收敛，$T_(a_(d_j,t))(X)$ 收敛到
$ T(X)=integral_G Div X dd x-integral_E Div X dd x+integral_K X dot nu dd mu. $
$T_(a_(d_j,t))(X)<=norm(X)_(infinity,K) C_(d_j)(t)$ 对每个 $j$ 成立，左边收敛，右边取下极限，得 $T(X)<=C_0 norm(X)_(infinity,K)$。因为 $t$ 只由代价选出，所以对所有场都成立。
#sub[再构造测度，避免假定新集合已有有限周长]
应用附录 A，得到承载在 $K$ 上的测度 $rho$ 与极向量 $zeta$，总质量至多 $C_0$。在 $K$ 外沿用 $mu,nu$。合并后的通量为
$ T(X)+integral_(K^c) X dot nu dd mu=integral_G Div X dd x $
对支撑在工作开集内的测试场成立。由附录 B，新周长为合并测度，因而
$ P(G;B)<=C_0+mu(B)-mu(K). $
代入 $C_0$，$mu(K)$ 抵消，再用 $S subset (E triangle H) inter B$，恰好得到第 05 段。拼接本身不需要 $r<r_0$。$overline(E triangle G)subset K subset B$ 与允许球条件合起来，才可以使用几乎极小性。
#v(1fr)
#src[SelectLevel　·　PatchLimit　·　ChoosePatch　·　Repair　·　Gluing]


#part[附录 G　·　回看第 10 段][小变形与弱散度的准备][第一变分证明　1 / 3]
第 10 段需要知道变形后的周长。对光滑曲面，这是熟悉的面积公式，但我们只有通量公式。办法是把新集合上的通量拉回旧集合。拉回后的场仅连续，所以本页先确认变形合法，再把通量公式推广到这样的场。附录 H 完成拉回，附录 I 估计体积变化。

设 $B$ 为开球，$Bc subset A$，$X in C_c^1(B;RR^n)$，在全空间作零延拓。写 $M_X=sup_y norm(D X(y))$。固定 $abs(t)M_X<1/2$。对 $Phi_(t)(y)=y-t X(y)$，由均值不等式
$ norm(Phi_(t)(y)-Phi_(t)(z))>=(1-abs(t)M_X)norm(y-z). $
故映射单射。任给 $z$，$y mapsto z+t X(y)$ 是完备空间上的压缩映射，其唯一不动点给出原像。$J_t=I-t D X$ 可逆，逆函数定理给出 $C^1$ 逆。沿参数从零到 $t$ 行列式不经过零，故 $det J_t>0$。在 $supp X$ 外映射恒等，单射性排除另一个点从内部映到这里。因此
$ Phi_(t)(B)=B, quad overline(E triangle Phi_(t)(E)) subset supp X subset B. $
#sub[把分布公式扩展到连续场]
$Phi_t$ 仅为 $C^1$，拉回时出现的余子式只保证连续，不能直接求散度。我们用“弱散度”代替。设 $Y$ 和 $g$ 都连续且紧支撑，$supp Y$ 紧包含于工作开集，并且对每个标量函数 $k in C_c^1(RR^n)$，
$ integral k g dd x=-integral nabla k dot Y dd x. $
取光滑非负单位卷积核 $rho_d$。令 $Y_d=rho_d ∗ Y$，$g_d=rho_d ∗ g$。对每个固定 $y$，用 $k(z)=rho_(d)(y-z)$，注意对 $y,z$ 求导相反，就得到
$ Div Y_(d)(y)=integral nabla rho_(d)(y-z) dot Y(z)dd z=g_(d)(y). $
充分小的 $d$ 保证 $Y_d$ 的支撑仍在开集内部。对 $Y_d$ 使用原始通量公式，
$ integral_E g_d dd x=integral Y_d dot nu dd mu. $
两边的被积函数在固定紧集上有统一界，又分别趋于 $g$ 和 $Y dot nu$，故可用控制收敛。这就证明了连续向量场只要有连续弱散度，也能使用同一公式。
#cue[正则性检查][把 $C_t$ 对空间变量直接微分会涉及 $X$ 的二阶导数。这里先在积分中将导数移到标量测试函数上，再用卷积恢复可用的散度公式，因此只需 $X in C^1$。]
#v(1fr)
#src[Deform.lean　·　WeakDiv.lean　·　WeakGreen.lean。压缩映射论证给出与代码等价的小扰动可逆性。]

#part[附录 H　·　回看第 10 段][只用体积换元，得到周长变换][第一变分证明　2 / 3]
要算 $integral_(Phi(E)) Div Y$，就用 $z=Phi(y)$ 换元回到 $E$，再认出右端仍是某个场的散度积分。于是通量公式给出新集合的 $mu$ 与 $nu$，整个过程不出现曲面。

省略下标 $t$，写 $Phi=Phi_t$、$J=D Phi$、$d=det J$、$C=d J^(-T)$。取紧支于工作开集的 $C^1$ 向量场 $Y$。令
$ W=d J^(-1) (Y compose Phi), quad g=d ((Div Y)compose Phi). $
$g$ 是换元后的散度，$g(y)=d(y)Div Y(Phi(y))$。$W$ 是拉回的场，因子 $d J^(-1)$ 恰好保证 $W$ 的弱散度就是 $g$，下面验证这一点。对 $k in C_c^1(RR^n)$，$k compose Phi^(-1)$ 仍为紧支 $C^1$ 函数。先换元 $z=Phi(y)$，再在全空间分部积分，
$ integral k g dd y &= integral k(Phi^(-1)(z))Div Y(z)dd z \
 &= -integral nabla(k compose Phi^(-1))(z) dot Y(z) dd z \
 &= -integral nabla k(y) dot W(y) dd y. $
这正是附录 G 的条件。因变形只发生在内部球，$W$ 仍紧支于开集。于是
$ integral_(Phi(E)) Div Y dd z
 = integral_E g dd y =integral Y(Phi(y))dot C(y)nu(y)dd mu(y). $
#sub[从通量中读出新的单位向量与质量]
令 $w=C nu$，先取测度 $norm(w)mu$，再由 $Phi$ 推前，即 $mu_(t)(D)=integral_(Phi^(-1)(D)) norm(w)dd mu$。$C$ 可逆，故 $w!=0$ 几乎处处成立。在 $Phi(y)$ 处置 $nu_t=w/norm(w)$，零集任取单位值。换元恒等式给出新集合的周长表示。因 $Phi^(-1)(B)=B$，附录 B 说明 $P(E_t;B)=integral_B norm(C nu)dd mu$。
#sub[逐因子微分]
按列展开 $det(I-t D X)$，一次项恰是只换一列的贡献之和 $-t Tr(D X)$。对 $J_t^(-1)J_t=I$ 求导，得零时刻逆矩阵导数为 $D X$。故 $C'_0=(D X)^T-Tr(D X)I$。对模长求导给出 $nu dot C'_0 nu=-Div_P X$。$D X$ 有界，$J_t$ 一致可逆，差商由可积常数控制，可以把导数移入周长积分。这就是第 10 段的 $-integral_B Div_P X dd mu$。
#v(1fr)
#src[Piola.lean　·　Push.lean　·　ImageBV.lean　·　Jacobi.lean　·　AreaPath.lean]

#part[附录 I　·　回看第 10 段][用带符号测试函数量出对称差][第一变分证明　3 / 3]
还缺第 10 段的体积估计 $abs(E triangle E_t)<=t(integral_B norm(X)dd mu+o(1))$。$E$ 的总体积可能无限，故只在 $B$ 内计量。仅估计局部体积差 $abs(abs(E_t inter B)-abs(E inter B))$ 会让流入和流出互相抵消，我们要估计的是 $abs(E_t triangle E)$。为此给每个位置一个可变的正负号。取 $f in C_c^1(B)$，$abs(f)<=1$，写
$ L_(f)(s)=integral_(E_s) f(z)dd z=integral_E f(Phi_(s)(y))det J_(s)(y)dd y. $
设 $V_s=X compose Phi_s^(-1)$。由 $D V_(s)(Phi_(s)(y))=D X(y)J_(s)(y)^(-1)$ 和行列式微分公式，
$ dd/(dd s) det J_s = -det J_s Tr(D X J_s^(-1)). $
行列式公式也可直接将 $J_(s+h)=(I-h D X J_s^(-1))J_s$ 展开到一阶得到。把 $f(Phi_s)$ 的导数 $-nabla f(Phi_s)dot X$ 一并代入，
$ L'_(f)(s)&=-integral_(E_s) Div(f V_s) dd z \
&=-integral f(Phi_(s)(y)) X(y)dot C_(s)(y)nu(y)dd mu(y). $
第一行可在固定紧集上对参数求导，第二行使用附录 H 的新通量公式。现在右端不再含 $D f$。这使下一步能对所有测试函数同时成立。
#sub[先统一估计，再取上确界]
给定 $epsilon>0$，记 $J=integral_B norm(X)dd mu<infinity$。因 $D X$ 有界，$C_s$ 一致趋于 $I$。选 $t>0$ 足够小使所有 $0<=s<=t$ 满足 $norm(C_s)<=1+epsilon/(J+1)$。这个选择与 $f$ 无关。均值定理给出
$ L_(f)(t)-L_(f)(0)<=t(J+epsilon). $
由附录 G，$E_t triangle E subset supp X subset B$，体积有限。在 $E_t without E$ 和 $E without E_t$ 中各取一个紧集，使漏掉的总体积小于 $delta$。用支撑在 $B$ 内的光滑截断分别在两个紧集上取一，两个截断的支撑不相交。两者之差 $f$ 的模长不超过一，使左端至少为 $abs(E_t triangle E)-2delta$。令 $delta arrow.b 0$，得到
$ abs(E_t triangle E)<=t(integral_B norm(X)dd mu+epsilon). $
$epsilon$ 任意，这正是第 10 段要的一阶上界。变号的 $f$ 在流入处取 $+1$，在流出处取 $-1$，所以两部分相加而不相消。
#v(1fr)
#src[Reynolds.lean　·　TestVolume.lean　·　DualVolume.lean　·　FlowCost.lean]

#part[附录 J　·　回看第 06、07 段][不用预设光滑边界的相对等周不等式][点对计数]
本页补两件事。先完成第 07 段从探针到集合体积的逼近，再由它推出第 06 段引用的相对等周不等式。等周的想法是，少数相的每一点附近总有许多多数相的点，所以跨相点对很多，而平移估计说，跨相点对不会超过周长允许的数量。

先补探针估计。设 $B$ 为开球，$Bc subset A$，不要求半径小于 $r_0$，也不要求球心约化。令 $D_+$ 为 $U=B inter (B-w)$ 内从空气进入水的起点，$D_-$ 为反方向的起点。取不交紧集 $J_+ subset D_+$、$J_- subset D_-$，两处遗漏体积各小于 $epsilon$。在 $U without J_-$ 内取紧支光滑截断 $psi$，使 $0<=psi<=1$ 且在 $J_+$ 上为一。则
$ integral_U psi(y)(chi_(E)(y+w)-chi_(E)(y))dd y>=abs(D_+)-2epsilon. $
因此第 07 段的界给出 $abs(D_+)$ 的上界。那里的单位方向是任意的，球心也不必约化，所以对每个 $w!=0$ 可另取 $v=w/norm(w)$，$L=norm(w)/2>0$，条件 $norm(w)^2=2L v dot w$ 成立。再用 $1-v dot nu<=2$，得到
$ abs(D_+)<=norm(w)mu(Bc ). $
把位移换成 $-w$ 并作平移，得到相反方向的同一估计。$w=0$ 时穿越集为空，结论显然。
#sub[在两个方向统计同一个点对集合]
现在 $B=B_(r)(x)$，$Bc subset A$。取少数相 $S$ 与多数相 $T$，均限制在 $B$ 内。令 $V=abs(S)>0$，选 $s>0$ 满足 $omega_n s^n=2V$，其中 $omega_n=abs(B_1(0))$。因 $V<=abs(B)/2$，有 $s<=r$。对每个 $y in S$，令 $p=y+(s/r)(x-y)$。则 $abs(p-x)<=r-s$、$abs(p-y)<=s$，所以
$ B_(s)(p) subset B inter B_(2s)(y). $
左边体积是 $2V$，整个少数相只有 $V$，故 $abs(B_(2s)(y)inter T)>=V$。先对 $y$ 积分，再改按位移 $w=z-y$ 积分，
$ V^2 &<=integral_S abs(B_(2s)(y)inter T)dd y \
 &=integral_(B_(2s)(0)) abs(S inter (T-w))dd w \
 &<=omega_n (2s)^n 2s mu(Bc )=2^(n+2)V s mu(Bc ). $
除以 $V$，代入 $s=(2V/omega_n)^(1/n)$，得 $V^(m/n)<=2^(n+2)(2/omega_n)^(1/n)mu(Bc )$。$V=0$ 时直接成立。全程只用通量公式、平移和 Fubini，没有用第 06 段的密度下界，故无循环。
#v(1fr)
#src[Translate.lean　·　Count.lean　·　Isoperimetry.lean。常数只须有限。]

#part[附录 K.1　·　回看第 09 段][平面校准和归一化常数][参照面积]
第 09 段把 $E$ 换成半空间，又把半空间换成 $E$。前一次需要半空间的周长测度，后一次需要半空间本身面积极小。这里用分部积分和一个常向量场同时给出两者，并定下常数 $c$。

先取通常的 Lebesgue 体积。以 $z$ 为原点，取正交坐标 $(q,s) in RR^m times RR$，最后一轴沿单位向量 $v$。半空间 $H$ 表示为 $s<=0$。对紧支 $C^1$ 场 $X$，沿水平各轴积分，其偏导积分由紧支性为零。只剩最后一项，
$ integral_H Div X dd x = integral_(RR^m) integral_(-infinity)^0 partial_s X_(n)(q,s) dd s dd q
 = integral_(RR^m) X_(n)(q,0)dd q. $
因此外法向为 $v$，周长测度是水平 Lebesgue 测度的推前。若参考体积是其常数倍 $beta$，周长也乘同一因子。任意正交坐标的因子相同，因为变换保持单位球，Haar 测度的常数倍由单位球体积决定。
#sub[校准为何给出极小性]
设 $G$ 为 Borel 集，$H triangle G$ 的闭包紧包含于球 $B$。任取紧集 $J subset B$。取 $0<=psi<=1$ 的光滑截断，支撑紧包含于 $B$，在 $J union overline(H triangle G)$ 的一个邻域恒一。令 $X=psi v$，则 $norm(X)<=1$，且 $Div X$ 在两相不同处为零。所以
$ mu_(H)(J) <= integral psi dd mu_H = integral_H Div X dd x
 = integral_G Div X dd x <= P(G;B). $
按内正则性对 $J$ 取上确界，即 $P(H;B)<=P(G;B)$。因此半空间满足 $Lambda=0$ 的比较条件，这也给出了满足题设的具体例子。
#sub[核的平面质量]
在半空间边界上换元 $q=r w$，得到
$ integral phi_z dd mu_H=beta r^m integral_(RR^m)(1/4-abs(w)^2)_+^2 dd w. $
右端的积分有限，且在原点附近严格正。令 $c$ 为 $beta$ 乘这个积分后的倒数。它与中心、半径、朝向全部无关。第 09 段对平面的比较由此有了准确的单位，“份平面面积”就是这里的参照值。
#v(1fr)
#src[SliceFrame　·　SliceFTC　·　SliceMeasure　·　FlatBV　·　Calibration　·　SupExample]

#part[附录 K.2　·　回看第 12 段][均值不等式的端点和统一性][避免循环的关键]
第 12 段从 $t arrow.b 0$ 比较到 $t=1$，用到了三件事，质量上界中的统一常数 $M$、下端点极限恰为 $f(z)$、从约化中心推广到所有边界中心。逐一补上。

第 06 段对每个满足 $2s<r_0$、$Bc _(2s)(z) subset A$ 的边界中心 $z$ 使用 $s,2s$ 比较，给出
$ mu(Bc _(s)(z))<=C s^m. $
这里 $C=3 dot 2^m omega_n$ 独立于 $z,s$。取 $M=max(1,c C)$。若 $2r<r_0$、$Bc _(2r)(x) subset A$ 且 $abs(z-x)<r/2$，则 $0<t<=1$ 时 $Bc _(r t)(z) subset Bc _(2r)(x)$。所以 $M$ 能同时控制第 12 段中大球质量与所有较小球的质量。
#sub[精确的下端点]
对约化点 $z$、$abs(z-x)<r/2$ 和 $0<t<=1$，记
$ Q(t)=c/(r t)^m integral K_0((y-z)/(r t)) dd mu(y). $
第 08 段保证对任意薄层阈值，在 $z$ 的所有充分小尺度都满足它。第 09 段先给任意误差再选阈值，故 $Q(t) -> 1$。对连续 $f$ 和 $s=(t^2/4-abs((y-z)/r)^2)_+$，有
$ abs(alpha/t^(m+4) integral f s^2 dd mu - f(z)Q(t))
 <= Q(t) sup_(abs(y-z)<=r t/2) abs(f(y)-f(z)). $
右端趋零，因 $Q$ 有界且 $f$ 在 $z$ 连续。这才给出第 12 段的下端点。上端 $t=1$ 由积分关于 $t$ 的连续性取到，即使测试场原先只对 $t<1$ 使用。
#sub[从约化中心推进到支撑中心]
固定 $x,r,f,b$。随中心 $z$ 改变时，被积函数由同一紧球上的常数控制，且核连续。故 $z mapsto integral f(y)K_((z-x)/r)((y-x)/r)dd mu(y)$ 连续。若不等式在一个支撑点严格失败，它会在该点邻域严格失败，而这个邻域有正周长，必含使不等式成立的约化点，矛盾。
#cue[逻辑顺序，没有循环][任意方向的平移界给相对等周，拼接给粗上界，两者合成两相密度，再由约化方向得到薄层。平面比较给核质量，最后才启动均值不等式。不能把待证的图像面积公式拿来初始化均值。]
#v(1fr)
#src[Foundation.lean　·　Reduction.lean　·　Seed.lean　·　Balance.lean]

#part[附录 L　·　回看第 15–18 段][把一次改善用到无穷多次][参数与推导复核]
#set par(leading:.86em)
第 15–18 段每一步都说“预先取得足够小”。这里把所有要求放在一起，确认它们相容，并且先选的数从不依赖后选的数。
#sub[先固定指数与工作邻域]
给定 $0<gamma<1/2$，附录 K.2 的 $M>=1$ 已固定，不依赖后面的 $a,e,R$。取 $a in (0,1/4)$ 使 $40M a^(1-2gamma)<=1$。设 $q=a^gamma$，得到 $40M a<=q^2<=q<1$，且 $a<=q$。第 15 段只需 $40M a<=q$，这里沿用代码稍强的选法，它用到 $gamma<1/2$。
#sub[再选面积误差与厚度阈值]
取 $tau=q a/16$。第 09 段中选整数 $N>5 c 2^n omega_n/tau$，取 $0<e_0<=1/(5N)$。对 $0<e<=e_0$，核质量误差至多 $5 c 2^n omega_n/N<tau$。令
$ delta=min(1,tau/(2M)), quad T=4(1/a+1), quad D=T/(1-q), quad Z=2D+8+2/a. $
选 $0<e<=min(e_0,a/2,1/(2M),1/8,1/(4Z))$。于是 $e<a$、$e M<=1/2$、$Z e<=1/4$ 同时成立。只要 $Lambda r<=delta e$，便有
$ M Lambda r(1+1/e)<= M delta(e+1)<=2M delta<=tau. $
最后才在给定的约化点 $x$ 选 $R$，同时满足 $4R<r_0$、$Bc _(4R)(x) subset A$、半径 $2R$ 内厚度为 $e/4$ 的初始薄层，以及 $Lambda R<=delta e$。各中心 $y in B_(R/2)(x) inter partial E$ 共用 $R$。迭代时 $e_j$ 下降，$Lambda r_j/e_j$ 不增，因此所有前提保持成立。选取顺序是 $gamma,M -> a,q,tau -> N,e_0 -> T,D,Z,delta -> e -> R$。
#sub[导数 Hölder 常数从哪里来]
设 $a_y=N_(H)(y)$，$d_y=N_(V)(y)>=1/2$。由 $norm(a_z)<=1$，
$ norm(a_y/d_y-a_z/d_z)
&<=norm(a_y-a_z)/d_y+(norm(a_z)abs(d_y-d_z))/(d_y d_z) \
&<=2norm(N(y)-N(z))+4norm(N(y)-N(z)). $
再用 $rho<=2abs(p-q)$，得到 $norm(nabla g(p)-nabla g(q))<=6C 2^gamma abs(p-q)^gamma$。由于投影范围是开圆盘，前面的可微性确实是通常的 Fréchet 可微性。若需在整张水平空间上写函数，可在圆盘外任意延拓，正则性只在开圆盘内主张。
#sub[方向唯一性再验一次]
若两种迭代产生不同的候选方向，在每一同尺度用第 17 段的方向比较，得到差至多 $8 e q^j$。让 $j$ 趋于无穷便知极限相同。由此，选取下一张近似平面时的自由度不会改变结论。
#v(1fr)
#src[Transfer.lean　·　Zoom.lean　·　Identify.lean　·　Frame.lean　·　Graph.lean]


#set text(size:12pt)
#set par(leading:.72em)
#part[核验与阅读][把讲稿里的命题对回 Lean][证明索引]
以下用课堂记号 $E$ 表示集合。代码里集合常名为 F，字母 E 多指环境空间。课堂使用标准欧氏体积。Lean 允许任意平移不变的 Haar 测度，它是标准体积的正常数倍，面积和体积的归一化同步调整。
#table(columns:(24%,42%,34%),inset:(x:6pt,y:4.5pt),stroke:none,fill:(i,j)=>if j==0 {ink} else if calc.odd(j){rgb("#edf5f4")},
 ..("讲稿位置","代码中的定位词","查验内容").map(t=>text(fill:white,font:sans,size:10pt)[#t]),
 [04、A–C],[supPerimeter_eq #linebreak() represents_of_sup],[上确界与局部表示],
 [05、D–F],[choose_patch #linebreak() glue_of_haar],[统一选阈值、拼接],
 [06–08、J],[iso_of_gauss #linebreak() tangent_of_translate],[两相体积与定向趋平],
 [09、K.1],[planes_of_haar #linebreak() single],[半空间与一份加权质量],
 [10、G–I],[transport_of_green #linebreak() first_variation],[面积导数、体积代价],
 [11–12、K.2],[density_one #linebreak() Balance.mean],[下端点、加权平均],
 [13–15],[Means.cancel #linebreak() Means.linear　improve],[消元与更薄的夹层],
 [16–18、L],[Step.track　Track.pair #linebreak() Field.graph],[方向极限与图像],
 [19、C],[Field.reduced #linebreak() theorem21_8_global],[识别法向、整体结论])
#sub[证明的适用范围]
对应项目 MaggiLean 的 Global218.lean。主要条件是 $E$ 与竞争集为 Borel 集、上确界形式的几乎极小性、标准边界代表、$Lambda r_0<=1$ 和 $n=m+1>=2$。完整证明用到标准实分析、测度论、线性代数、泛函分析和微积分定理。没有把 De Giorgi 结构定理、Allard 正则性或调和极限列为前提。这里是人工整理的数学推导，Lean 验证的对象是项目中的形式化命题。第 11–14、20–21 段关于理想薄膜、外力、压力与调和极限的说明只是直觉，没有形式化。
#sub[三处采用不同但有效的路线]
第 08 段的质量上界，讲稿用两倍半径切割，Lean 用约化点的 Represents.upper。第 19 段的密度下界，讲稿用相对等周，Lean 用均值不等式导出的 Balance.lower。附录 G 的小变形可逆性，讲稿用压缩映射，Lean 用导数接近恒等映射的定理。三处都不使用待证的图像或零测结论。
#src[题目来源　Francesco Maggi, Sets of Finite Perimeter and Geometric Variational Problems, Cambridge University Press, 2012, Theorem 21.8, p. 282。讲稿按本地 Lean 工程重写，未逐页复现原书第 353 页。]

#set par(leading:.78em)
#show math.equation.where(block:true):set block(above:7pt,below:7pt)
#part[可单独打印　·　定稿][上台前的一页纸][85 分钟讲解　+　5 分钟答疑]
#sub[00–13　尖角为什么留不住？]
削角省 $(2-sqrt(2))r$，只去掉面积 $r^2\/2$，自由体积下 $V in L^infinity (A)$，共用 $Lambda=norm(V)_(L^infinity (A))\/sigma$，放大后为 $Lambda r$。题设　$A$ 开，$E,F$ 为 Borel 集，$E$ 局部有限周长且取标准代表。$B=B_(r)(x)$，$0<r<r_0$、$Bc subset A$，$0<=Lambda r_0<=1$，$overline(E triangle F) subset B$。$P(E;B)<=P(F;B)+Lambda abs(E triangle F)$。目标　$C^(1,gamma)$（$0<gamma<1/2$）、相对开、奇异集 $HH^m$ 零测。#strong[过渡]　还没有曲面，面积怎么量？
#sub[13–26　从里面量面积，再造竞争集]
通量公式给 $mu,nu$，约化点的平均法向趋于单位向量。剪接缝的位置可选，得 $integral phi dd mu<=integral phi dd mu_H+(L+Lambda)abs(S)$。挖空或填满给上界，等周给下界。若少数相太小，它在半径 $R\/2$ 就会消失。
$ f(s)^(m) (t-s)<=D f(t)^(m+1) quad ==> quad f(R)>=c_0 R. $
等周由通量和平移得到。#strong[过渡]　两相都有体积，可以数点对了。
#sub[26–39　分开两相，校准加权面积]
$norm(v)=1$、$L>0$、$norm(w)^2<=2L v dot w$ 时，反常穿越体积至多 $L integral_(Bc )(1-v dot nu)dd mu$。水若悬在空气上方，点对太多，矛盾（用到 $16r$ 球）。与半空间互换得 $abs(A(p)-1)<=tau$。#strong[过渡]　轻推界面，面积怎样变？
#sub[39–54　测试场从哪里来]
固定边值，无外力和体积约束，二次能量极小者满足 $Delta H=0$。取 $P=I-nu ⊗ nu$，用场中第二项消去 $s^2 b dot P xi$。
$ s=(t^2/4-abs(xi)^2)_+, quad X=r(f s^2 xi+s^3/6 b), quad G=integral f s^2 dd mu, $
$ ((alpha G)/t^(m+4)+M Lambda r(1+norm(b))t)' >=0 quad (0<=f<=2 "对" mu "几乎处处"). $
#strong[过渡]　均值只给上界。令 $h=v dot u\/e$，对正负高度各加一。
#sub[54–66　核心板书不要擦]
$ 1±h<=A±B+tau quad ==> quad abs(h-B)<=2tau quad ==> quad abs(h-p dot b_(star))<=4tau+10M a^2<=(q a)/2. $
靠 $A<=1+tau$ 消去一。尚无图像，展开核得 $w=v-e b_(star)$。取 $q=a^gamma$、$40M a<=q$、$tau=q a\/16$。单位化并验球冠两相，$e -> e q$。#strong[过渡]　下一轮条件还成立吗？
#sub[66–85　从一列平面到一张图]
在每个中心迭代。次序 $a,q,tau -> e -> R$，比值 $Lambda r_j\/e_j$ 不增。探针给 $norm(v-w)<=4(e+d)$，故 $N$ Hölder 连续，弦余项 $O(rho^(1+gamma))$。弦不陡给单射，两相分离给满射，随后求导。几乎处处 $N=nu$，平均得每点约化。密度下界加五倍球覆盖给面积零测。
#cue[85–90　答疑][半重双平面（$rho<e$）　·　定体积须补偿，可能有压力　·　有没有假定光滑　·　零测不等于空集]
