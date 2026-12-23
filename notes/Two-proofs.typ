#set page(paper:"a4",margin:(x:22mm,y:23mm),header:[#text(size:9pt,fill:rgb("246c69"))[几何分析  /  MAGGI 21.8  #h(1fr)  有限周长集与正则性]],footer:context [#text(size:9pt,fill:gray)[学习笔记  ·  两种证明与引用范围 #h(1fr) #counter(page).display("1 / 1",both:true) ]])
#set text(font:("Libertinus Serif","Songti SC","Heiti SC"),size:12pt,lang:"zh",fill:rgb("192d40"))
#set par(justify:true,leading:.89em,spacing:1em)
#let head(t)=block(above:18pt,below:8pt)[#text(size:14pt,weight:"bold",fill:rgb("156764"))[#t]]
#let title(t)=block(above:0pt,below:14pt)[#text(size:21pt,weight:"bold")[#t]]
#let boxnote(t)=block(width:100%,inset:11pt,fill:rgb("ebf4f3"),radius:3pt,above:10pt,below:10pt)[#t]
#let src(url,t)=text(fill:rgb("146675"))[#link(url)[#underline[#t]]]
#let RR = math.RR
#let book(p)=src("https://books.google.com/books?id=KvMgAwAAQBAJ&pg=PA"+str(p))[原书第 #p 页]
#let ss(p,t)=src("https://link.springer.com/content/pdf/10.1007/s00526-023-02495-6.pdf#page="+str(p),t)
#title[定理 21.8　把对称差写成一个积分]
#book(282)　设 $n>=2$，$A subset RR^n$ 开，$E$ 是 $A$ 内的 $(Lambda,r_0)$ 周长极小集，且 $Lambda r_0 <= 1$。记 $m=n-1$。在 $A$ 内按惯例取 $partial E="spt " abs(D chi_E)$ 的代表。
#boxnote[
*目标*　对每个 $0<gamma<1/2$，$A inter partial^* E$ 都是 $C^(1,gamma)$ 超曲面，在 $A inter partial E$ 中相对开，且 $cal(H)^m (A inter (partial E without partial^* E))=0$。
]
#head[证明一　固定集合 E，把误差吸收到泛函中]
取任意球 $U=B_R(a)$，其闭包包含于 $A$ 且 $R<r_0$。对每个满足 $E triangle F$ 紧包含于 $U$ 的允许竞争集，已知
$ P(E;U) <= P(F;U)+Lambda abs(E triangle F). $
在 $U$ 上定义 $H=Lambda (2 chi_E - 1)$。这个函数由固定的 $E$ 决定，对所有竞争集使用同一个 $H$。在 $E without F$ 上，$H$ 和 $chi_E-chi_F$ 分别为 $Lambda$ 和 1。在 $F without E$ 上，两者同时变号。故
$ integral_U H (chi_E-chi_F) dif x = Lambda abs(E triangle F). $
把这个恒等式代回比较条件，移项即得
$ P(E;U)-integral_(U inter E) H dif x <= P(F;U)-integral_(U inter F) H dif x. $
这恰好是 Schmidt 与 Schütt 的 #ss(6)[定义 2.3]。$E$ 在 $U$ 中周长有限，且 $H in L^infinity(U)$。这里用的是定义在整个球上的变分平均曲率，无须在边界上给 $H$ 取迹。
#head[套用公开论文，逐项得到结论]
#ss(8)[定理 2.8] 给出约化边界的局部图像、相对开性与奇异集零测结论。单用该定理，$p=infinity$ 时指数仅为 $1/4$。再用 #ss(12)[定理 3.3 及脚注 3]，指数范围扩大为 $0<alpha<1$。特别可取任意 $alpha=gamma in (0,1/2)$。
在定理 2.8(ii) 中取 $s=n-1 in (n-8,n]$，便得球内奇异集的 $cal(H)^m$ 测度为零。用可数个这样的球覆盖 $A$，前两项是局部性质，零测集的可数并仍为零。证毕。
#parbreak()
#text(size:10pt,fill:rgb("366163"))[本页是用公开论文作引理的独立推导。原书第 353 页未取得。下一页说明如何减少所引结论，后两页用原书的迭代方法证明同一目标。]
#pagebreak()
#title[如何直接得到 1/2 指数？]
第一种证明还可以缩短所需的理论准备。用同一篇论文的定理 2.8 和定理 2.11，就可以省去定理 3.3 中为获得更高指数所做的分析。
#head[从周长差读出 Hölder 指数]
在第 1 页构造的球 $U$ 中，固定一个约化边界点 $x$。由 #ss(8)[定理 2.8(i) 与脚注 2]，存在较小邻域 $V$，使其中整片边界是 $C^(1,1/4)$ 图像。尤其可以使用以 $C^1$ 为前提的 Tamanini 判据。
取 $y in V inter partial E$，令 $B_r(y)$ 紧含于 $V$，并记
$ Psi(E,B_r(y))=P(E;B_r(y))-inf_F P(F;B_r(y)), $
下确界取遍满足 $E triangle F$ 紧包含于 $B_r(y)$ 的竞争集。因为对称差包含在球中，原题给出
$ 0 <= Psi(E,B_r(y)) <= Lambda omega_n r^n. $
#boxnote[
#ss(9)[定理 2.11] 的判据要求对邻近边界点一致地有 $Psi <= C r^(n-1+2 alpha)$。取 $alpha=1/2$ 就有 $n-1+2 alpha=n$。因此在较小邻域内得到 $C^(1,1/2)$，从而得到题目要求的每个 $C^(1,gamma)$，$0<gamma<1/2$。
]
为使允许的半径一致，可先取 $x$ 的小邻域 $W$ 紧含于 $V$，再将所有半径限制在 $min(r_0,"dist"(W,partial V))$ 以下。相对开性和零测性仍按第 1 页处理。这里的端点是借助额外定理得到的加强，原书 21.8 没有声称该端点。
#head[资料与引用范围]
Thomas Schmidt 与 Jule Helena Schütt，#src("https://doi.org/10.1007/s00526-023-02495-6")[The optimal Hölder exponent in Massari’s regularity theorem]，Calc. Var. 62, 161 (2023)。页码均按出版版 PDF。作者以 #src("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0] 发布。本文重写了针对 Maggi 假设的应用，未改动所附英文论文。
#parbreak()
#ss(5)[第 5 页] 约定取密度为 1 的代表，其边界等于约化边界的闭包。局部上这就是周长测度的支撑，与原题约定一致。定理 2.8 和 2.11 在论文中作为已有结果引用，定理 3.3 有证明。若课程要求讲解正则性机制，建议用第 3–4 页做主体。
#head[课堂上如何选择证明？]
第一种方法用到的关键技巧是先固定 $E$。若把 $H$ 错写成随 $F$ 变化的函数，比较的两边就不再是同一个泛函。可先把 $F$ 分别取成从 $E$ 中挖去小块、向 $E$ 添加小块，检查两个符号。此法适合先讲清结论，主要的正则性分析来自所引用的定理。
#parbreak()
下一种方法只需把密度估计和单步改善作为已知结果。它展示如何比较不同位置、不同尺度的法向，最后由单调性得到一张图。可在报告中把这部分作为完整展开的环节。
#pagebreak()
#title[证明二　从尺度衰减到连续法向]
这两页直接推导定理 21.8 的定性结论。采用原书记号的简化形式，引用 §21.4 的密度估计和 #book(352) 的引理 26.4。下文不假定定理 26.3，也没有使用第 1 页的正则性定理。这里不复原第 353 页文字或定理 26.3 的所有定量常数。
#head[准备　柱形 excess 与周长下界]
令 $mu=abs(D chi_E)$，以 $nu_E$ 表示外法向。$C(y,s,v)$ 是中心为 $y$、轴向为单位向量 $v$、半高和底半径均为 $s$ 的开柱体。令
$ e(y,s,v)=1/(2s^m) integral_(C(y,s,v)) abs(nu_E-v)^2 dif mu. $
在紧含于 $A$ 的局部区域，对每个边界点和充分小的 $s$，有 $c s^m <= mu(B_s(y)) <= C s^m$。取 $x in A inter partial^* E$，令 $v=nu_E(x)$。由约化边界定义，$nu_E$ 在球内相对 $mu$ 的均值趋于 $v$。利用 $abs(nu_E-v)^2=2(1-nu_E dot v)$、密度上界和 $C(x,s,v) subset B_(2s)(x)$ 可知 $e(x,s,v) arrow.r 0$。
#head[每个邻近边界点都能开始迭代]
固定 $0<gamma<1/2$。按引理 26.4，存在 $0<a<1$、$K=a^(-(m+2 gamma))$ 及阈值 $epsilon>0$，令
$ Q(y,s,w)=max{e(y,s,w), K Lambda s}. $
只要中心在边界、柱体在区域内、$s<r_0$ 且 $Q<=epsilon$，就有新方向 $w'$ 使
$ Q(y,a s,w')<=a^(2 gamma) Q(y,s,w), quad abs(w'-w)<=C sqrt(Q(y,s,w)). $
取足够小的 $R$，使 $B_(4R)(x)$ 紧含于 $A$，$4R<r_0$。若 $y in B_R(x) inter partial E$，则 $C(y,R,v) subset C(x,2R,v)$。于是对所有这些 $y$ 一致地有
$ Q(y,R,v) <= delta := max{2^m e(x,2R,v),K Lambda R}. $
缩小 $R$ 可令 $delta$ 任意小。设 $s_j=a^j R$，从 $v_0=v$ 开始反复选择新方向。即使方向转动，各柱体也始终在 $B_(4R)(x)$ 中。故
$ Q(y,s_j,v_j)<=delta a^(2 j gamma), quad abs(v_(j+1)-v_j)<=C sqrt(delta) a^(j gamma). $
几何级数收敛，因而 $v_j$ 趋于单位向量 $N(y)$，尾和给出 $abs(N(y)-v_j)<=C' sqrt(delta) a^(j gamma)$。其中 $C'$ 可依赖 $n,gamma$，与中心 $y$ 无关。
#head[即便只知道衰减，也可以补出方向控制]
由 $B_(a s)(y)$ 同时位于两个新旧柱体内，利用平方三角不等式和密度下界有
$ c (a s)^m abs(w-w')^2 <= 4 s^m e(y,s,w)+4(a s)^m e(y,a s,w'). $
代入 $Q$ 的单步衰减，再除以左侧尺度，得到 $abs(w-w')^2 <= C(a,n) Q(y,s,w)$。因此不必另行假定每次转动的角度都很小。
#pagebreak()
#title[从法向估计得到整片图像]
#head[用公共小球比较法向]
对 $0<t<=R$，取 $s_(j+1)<t<=s_j$。球 $B_t(y)$ 包含于 $C(y,s_j,v_j)$，所以利用上一页的尾和、密度上界和 $s_j<t/a$ 得到
$ integral_(B_t(y)) abs(nu_E - N(y))^2 dif mu <= C delta t^m (t/R)^(2 gamma). $
除以密度下界 $c t^m$，可见平均法向趋于单位向量 $N(y)$。因此每个这样的 $y$ 都是约化边界点，且其外法向为 $N(y)$。这已经证明了相对开性。
若 $y,z$ 是邻近的两个边界点且 $0<d=abs(y-z)<R/2$，在 $B_d(y) subset B_(2d)(z)$ 上对两条估计求和，再除以 $mu(B_d(y))>=c d^m$，得到
$ abs(N(y)-N(z)) <= C sqrt(delta) (d/R)^gamma. $
#head[为何边界没有多层？]
旋转坐标使 $x=0$，$v=e_n$。取 $delta$ 足够小，由上一页尾和，所有 $N(y)$ 与 $e_n$ 距离小于 $1/4$。于是对 $w=(w',w_n)$ 满足 $w_n>=abs(w')$，在 $B_R$ 内有
$ D_w chi_E = - (w dot nu_E) mu <= 0. $
在较小球内卷积非负光滑核，所得函数沿这些方向单调不增。令核半径趋零，可知若两点都是 Lebesgue 点，且连线沿上述方向向上，则上点的示性函数值不超过下点。
任一边界点附近两相都占正体积。因此在较小球内，以它为顶点的严格上锥内只能有外部点，否则可在顶点附近选外部 Lebesgue 点、在上锥内选内部 Lebesgue 点，违反单调性。下锥同理。取足够小的直柱体，上下底分别落在原点的上、下锥内。每条竖线必穿过边界，锥性质又保证只穿过一次。两图像点也不能落在彼此的严格锥内，故图函数 $u$ 的 Lipschitz 常数至多为 1。
#head[收尾]
几乎处处有 $nabla u(p)=-N'(p,u(p))/N_n(p,u(p))$，其中 $N'$ 是水平分量。分母有正下界，右侧为 $gamma$-Hölder 连续函数。由卷积逼近可知 $u in C^(1,gamma)$。最后 $mu$ 集中于约化边界，取奇异集的任一紧子集并用 $mu$ 任意小的开集包住。由 $5r$ 覆盖引理及 $mu(B_r)>=c r^m$，放大球直径的 $m$ 次幂之和可任意小。奇异集在 $A$ 中相对闭，可用可数个紧集穷尽，故其 $cal(H)^m$ 测度为零。证毕。
