#set page(paper:"a4",margin:(x:22mm,y:23mm),header:[#text(size:9pt,fill:rgb("246c69"))[几何分析  /  MAGGI 21.8  #h(1fr)  有限周长集与正则性]],footer:context [#text(size:9pt,fill:gray)[学习笔记  ·  Allard 证明路线 #h(1fr) #counter(page).display("1 / 1",both:true) ]])
#set text(font:("Libertinus Serif","Songti SC","Heiti SC"),size:12pt,lang:"zh",fill:rgb("192d40"))
#set par(justify:true,leading:.82em,spacing:1em)
#let head(t)=block(above:12pt,below:6pt)[#text(size:14pt,weight:"bold",fill:rgb("156764"))[#t]]
#let title(t)=block(above:0pt,below:14pt)[#text(size:21pt,weight:"bold")[#t]]
#let boxnote(t)=block(width:100%,inset:11pt,fill:rgb("ebf4f3"),radius:3pt,above:10pt,below:10pt)[#t]
#let src(url,t)=text(fill:rgb("146675"))[#link(url)[#underline[#t]]]
#let RR = math.RR
#title[周长几乎极小集的约化边界为何正则？]
这是拓展笔记。#src("https://books.google.com/books?id=KvMgAwAAQBAJ&pg=PA282")[原书第 282 页定理 21.8] 要求 $Lambda r_0 <= 1$，指数范围为 $0<gamma<1/2$。下文借助 De Giorgi 和 Allard 定理推导更强结论。二维提升也超出原定理范围。
#head[问题与结论]
设 $A subset RR^n$ 开，$n>=2$，$m=n-1$。设 $E$ 在 $A$ 中局部有限周长，记 $mu=abs(D chi_E)$，$P(E;B)=mu(B)$。在 $A$ 内选取满足 $partial E="spt "mu$ 的代表。令 $Lambda>=0$，$r_0>0$。若对每个 $B=B_r(x)$ 满足 $overline(B) subset A$、$r<r_0$，以及每个在 $B$ 内作紧支撑修改的局部有限周长集 $F$，都有
$ P(E; B) <= P(F; B) + Lambda abs(E triangle F), $
其中 $triangle$ 表示对称差，竖线为体积，则有如下结论。
#boxnote[
对任意 $0<alpha<1$，在每个 $x in A inter partial^* E$ 附近，整片边界都是 $C^(1,alpha)$ 图像，且全部属于约化边界。因此 $A inter partial^* E$ 在 $A inter partial E$ 中相对开。奇异集 $Sigma=(A inter partial E) without partial^* E$ 满足 $cal(H)^m (Sigma)=0$。在 $n=2$ 时，图像还具有 $C^(1,1)$ 正则性。
]
#head[第一步　单个约化边界点提供什么信息？]
记 $omega_m$ 为 $m$ 维单位球体积。约化边界 $partial^* E$ 由支撑上满足 $D chi_E(B_r(x))/mu(B_r(x))$ 在 $r arrow.r 0$ 时趋于单位向量的点构成。该向量按此约定是内法向。De Giorgi 结构定理给出可数 $m$ 维可求长性以及
$ mu=cal(H)^m floor.l partial^* E, quad lim_(r arrow.r 0) mu(B_r(x))/(omega_m r^m) =1 quad (x in partial^* E inter A). $
这里 $floor.l$ 表示测度限制。第二式在每一个约化边界点成立。它只描述以该点为中心的小球内有多少面积。要让整个邻域变成图像，还要利用周长比较条件控制平均曲率。
#head[阅读定位]
#src("https://math.stanford.edu/~lms/ntu-gmt-text.pdf#page=52")[Simon，第三章 §4，定理 4.4 与公式 (13)]，印刷页 97–100。该讲义把超曲面的维数写成 $n$，在本文中对应 $m$。
#pagebreak()
#title[从周长比较到有界平均曲率]
#head[第二步　控制变形扫过的体积]
固定上一页所述的球 $B$。令 $X in C_c^1(B; RR^n)$，以 $Phi_t$ 表示它生成的流，取 $F_t=Phi_t(E)$。因为流在支撑外不动，$E triangle F_t$ 紧包含于 $B$。我们先证
$ limsup_(t arrow.r 0) abs(E triangle F_t)/abs(t) <= integral_B abs(X) dif mu. $
取任意 $psi in C_c^1(B)$ 且 $abs(psi)<=1$。令 $I(s)=integral_(F_s inter B) psi(y) dif y$，$J_s=det D Phi_s$。换元后对时间求导，利用流的恒等式 $D Phi_s X=X compose Phi_s$ 和雅可比公式，得到
$ I'(s) &= integral_(E inter B) "div" ((psi compose Phi_s) J_s X) dif x \
&= - integral_B (psi compose Phi_s) J_s X dot dif D chi_E . $
第一行也可由对 $Phi_(s+h)=Phi_s compose Phi_h$ 的换元公式在 $h=0$ 处求导得到。为使散度运算经典成立，可先取光滑 $X$，最后由 $C^1$ 逼近延拓一阶变分估计。由于 $J_s$ 一致趋于 1，积分后有
$ abs(I(t)-I(0)) <= abs(t) (1+o(1)) integral_B abs(X) dif mu. $
误差与 $psi$ 无关。对所有这样的 $psi$ 取上确界，左侧得到 $chi_(F_t)-chi_E$ 的 $L^1$ 范数，即对称差体积，所需估计得证。
#head[第三步　双向变分]
以 $T_y$ 表示约化边界的近似切平面。切向面积公式给出
$ P(F_t;B) - P(E;B) = t integral_B "div"_(T_y) X(y) dif mu(y) + o(abs(t)). $
将它和体积估计代回比较不等式，分别令 $t$ 从正负两侧趋于零，得到
$ abs(integral_B "div"_(T_y) X dif mu) <= Lambda integral_B abs(X) dif mu. $
由光滑向量场在 $L^1(mu)$ 的稠密性和对偶性，存在向量场 $H$ 满足
$ integral_B "div"_(T_y) X dif mu = - integral_B H dot X dif mu, quad norm(H)_(L^infinity(mu)) <= Lambda. $
这就是 Allard 定理所需的广义平均曲率控制。各球上得到的 $H$ 在重叠区域几乎处处相同。参看 #src("https://math.stanford.edu/~lms/ntu-gmt-text.pdf#page=56")[Simon 第四章 §2] 和 #src("https://arxiv.org/pdf/2306.02490#page=2")[DGS 公式 (2.1)–(2.2)]。
#pagebreak()
#title[从一个点到整片边界]
#head[第四步　核对 Allard 定理的假设]
固定 $x in A inter partial^* E$ 和 $alpha in (0,1)$。选 $r<r_0$ 使 $overline(B_r(x)) subset A$，把该球放大到单位球。令 $M_r(S)=r^(-m) mu(x+r S)$，其中 $S subset B_1(0)$ 为 Borel 集。下面逐项核对 #src("https://arxiv.org/pdf/2306.02490#page=3")[De Philippis、Gasparetto 和 Schulze（DGS）的定理 2.1]。
#boxnote[
*支撑和密度*　原点属于 $M_r$ 的支撑。第一步保证 $M_r$ 是可求长测度，且其 $m$ 维密度几乎处处为 1。

*质量*　第一步还给出 $M_r(B_1)/omega_m arrow.r 1$。给定定理中的阈值 $delta_0>0$，取充分小的 $r$ 就有 $M_r(B_1)<=(1+delta_0)omega_m$。

*曲率*　在第三步的变分恒等式中取 $X(y)=Y((y-x)/r)$，链式法则给出 $H_r(z)=r H(x+r z)$。故 $norm(H_r)_infinity <= r Lambda$，再缩小 $r$ 即可使它不超过 $delta_0$。
]
因此在 $B_(1/2)$ 中，$M_r$ 的支撑是一个 $C^(1,alpha)$ 图像与球的交。缩放回去后，$partial E$ 在 $x$ 附近就是这一正则图像。这里可以对每个 $alpha<1$ 分别选择尺度，未主张阈值对 $alpha$ 一致。
#head[第五步　图像上的每一点都属于约化边界]
在图像内部取一个小圆柱，使图像把圆柱分成上、下两个连通开集。两侧均有 $D chi_E=0$，故 $chi_E$ 在各侧几乎处处为常数。两个常数只能是 0 和 1，且必须不同。否则整个圆柱中 $D chi_E=0$，与图像落在周长测度的支撑上矛盾。
因此局部的 $E$ 在零测集意义下正好是图像的一侧。其测度论单位法向由图像的连续法向给出。对任何图像上的点，法向在收缩球中的加权平均都趋向该点的单位法向，这正是约化边界的定义。于是 $A inter partial^* E$ 在 $A inter partial E$ 中相对开。
#head[证明的关键区分]
周长测度集中在约化边界上只推出 $mu(Sigma)=0$。要得到 $cal(H)^m(Sigma)=0$，还需要在整个支撑上建立统一的面积下界。
#pagebreak()
#title[奇异集的零测性与二维情形]
#head[第六步　把周长零测转成 Hausdorff 零测]
有界平均曲率的单调性公式表明，对 $B_s(y)$ 紧含于 $A$ 的半径，
$ exp(Lambda s) mu(B_s(y))/(omega_m s^m) $
随 $s$ 单调不减。该式可由径向场 $X(z)=eta(abs(z-y))(z-y)$ 代入第三步得到。取非负递减截断 $eta$，记 $rho=abs(z-y)$，则切向散度为 $m eta+rho eta' abs(nabla_T rho)^2 >= m eta+rho eta'$。逼近球的示性函数即得 $s f'(s) >= (m-Lambda s) f(s)$，其中 $f(s)=mu(B_s(y))$，不等式按分布理解。参看 #src("https://math.stanford.edu/~lms/ntu-gmt-text.pdf#page=60")[Simon 第四章 §4]。
对任意 $x in "spt "mu inter A$，选 $y in partial^* E inter B_(s/2)(x)$。由第一步的密度及单调性，
$ mu(B_s(x)) >= mu(B_(s/2)(y)) >= exp(-Lambda s/2) omega_m (s/2)^m. $
故对紧集 $K subset A$ 上充分小的球有统一下界 $c s^m$。令 $U$ 为包含 $Sigma inter K$ 的开集且 $mu(U)<epsilon$。由 $5r$ 覆盖引理，可取互不相交、半径任意小且包含于 $U$ 的球 $B_i$，中心在 $Sigma inter K$ 上，各球放大五倍覆盖该集。于是
$ sum_i (10 r_i)^m <= (10^m/c) sum_i mu(B_i) <= (10^m/c) epsilon. $
先让半径上限趋于零，再令 $epsilon arrow.r 0$，最后用紧集穷尽 $A$，即得 $cal(H)^m(Sigma)=0$。
#head[第七步　平面曲线的指数可以到 1]
当 $n=2$ 时，在局部图像 $y=u(t)$ 上用 $u+tau phi$ 作比较，$phi$ 光滑且有紧支撑。取 $tau$ 足够小，修改限制于允许的球内。对称差体积为 $abs(tau) integral abs(phi)$，对弧长泛函作双向变分得
$ abs(integral (u')/sqrt(1+(u')^2) phi' dif t) <= Lambda integral abs(phi) dif t. $
因此 $w=u'/sqrt(1+(u')^2)$ 的弱导数有界，$w$ 局部 Lipschitz。在紧子区间上 $abs(w)$ 一致小于 1，故 $u'=w/sqrt(1-w^2)$ 也局部 Lipschitz，即 $u in C_"loc"^(1,1)$。证毕。
#head[原书路线的对照资料]
#src("https://arxiv.org/pdf/1409.6652#page=26")[Cicalese、Leonardi 和 Maggi，定理 4.1 与注记 4.2] 给出了指数提升及二维推导。其起点依赖 Maggi 定理 26.3。本文第四步改为引用 DGS 定理 2.1，其证明见该文第 3–10 页。
