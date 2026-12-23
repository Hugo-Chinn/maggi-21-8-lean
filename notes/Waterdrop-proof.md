# 水滴的边界为什么会变平？

## Maggi 21.8 的一条独立证明路线

这是一份欧氏空间、余维一、各向同性周长的数学证明笔记。它采用平均值不等式处理高度极限，和原书的柱形 excess 证明路线不同。下面的推导没有经过 Lean 核验。

设 $n=m+1\ge2$，$A$ 开，$E$ 在 $A$ 中局部有限周长。对 $B_r\Subset A$、$r<r_0$、$E\triangle F\Subset B_r$ 假设
$$
P(E;B_r)\le P(F;B_r)+\Lambda |E\triangle F| .
$$
取 $\Lambda\ge0$ 且 $\Lambda r_0\le1$。记 $\mu=|D\chi_E|$，$D\chi_E=\sigma\mu$，$|\sigma|=1$ 在 $\mu$ 几乎处处成立。这里 $\sigma$ 是内法向，外法向为 $-\sigma$。边界采用 $S=\operatorname{spt}\mu$ 在 $A$ 内的标准代表。$S_*$ 为满足球平均极限存在且长度为一的支撑点。目标是证明 $S_*$ 相对开、局部为 $C^{1,\gamma}$ 图像，对每个 $0<\gamma<1/2$ 成立，且 $\mathcal H^m(S\setminus S_*)=0$。所有支撑与结论均局限于 $A$。

### 可以公开列在黑板一角的基础工具

使用 Radon 测度的表示、极分解与弱星紧性，欧氏球的 Besicovitch 微分定理，卷积、Fubini、极坐标、光滑换元、5 倍球覆盖，以及调和函数的平均值刻画和内点二阶估计。以下给出用到的 BV 技巧的推导，允许课堂直接引用其中的紧性及等周不等式。证明中从不预先认定 $\mu=\mathcal H^m\llcorner S_*$，也不把 $I-\sigma\otimes\sigma$ 预先解释为已存在的几何切平面。

## 1. 先给每滴水一个体积和周长下界

**三个基本事实。** 变差的下半连续性来自对光滑紧支撑、模长不超过一的测试场取上确界。局部 BV 紧性可以用
$$
\|u-u*\rho_\epsilon\|_{L^1(K)}
\le \epsilon |Du|(K_{2\epsilon})
$$
来证，核支撑在 $\epsilon$ 球中，$K_t$ 表示开 $t$ 邻域。先对光滑函数沿线段积分，再卷积逼近即可。固定 $\epsilon$ 时卷积族局部一致有界且等度连续，取对角子列得到 $L^1_{\rm loc}$ 紧性。示性函数的强极限仍为示性函数。

对有界有限周长集 $G$，只需要非尖锐的 $|G|^{m/n}\le C_n P(G)$。一个简证是先对紧支撑光滑 $u$ 用每个坐标方向的微积分基本定理得 $|u|\le g_i(\widehat x_i)=\int|\partial_i u|\,dx_i$。将 $n$ 个不等式相乘并取 $1/(n-1)$ 次幂，再用
$$
\int\prod_i g_i(\widehat x_i)^{1/(n-1)}
\le\prod_i\left(\int g_i\right)^{1/(n-1)}
$$
即可。这个积分不等式在二维是 Fubini，高维先对 $x_n$ 用 $n-1$ 项 Hölder，再对剩余变量把 $g_n$ 用指数 $n-1$ 分离，对其他项用低一维结论。对 $u=\chi_G*\rho_\epsilon$ 取极限。

**切球不需要完整的 BV 迹定理。** 令 $u,v$ 为两相的示性函数，在 $B_t$ 内用 $v$，外部用 $u$。对几乎每个 $t<R$，
$$
|Dw|(B_R)\le |Dv|(B_t)+|Du|(B_R\setminus\overline B_t)
+\int_{\partial B_t}|u-v|\,d\mathcal H^{n-1}.
\tag{1}
$$
取径向截断 $\eta$ 在 $B_t$ 等于一，在 $B_{t+h}$ 外等于零，过渡区线性下降。对 $\eta v+(1-\eta)u$ 用分布乘积法则和变差三角不等式。过渡项由 $h^{-1}\int_{B_{t+h}\setminus B_t}|u-v|$ 控制。极坐标和一维微分定理给出上式。两变差测度只在可数个半径上给球面正质量。分段线性截断可光滑逼近，或直接对径向折线做一维卷积。球面上的值取体积代表，结论只用几乎每个半径。

**密度。** 以 $x\in S$ 为中心，写 $V(t)=|E\cap B_t(x)|$。由于分布导数在连通开集上为零蕴含函数几乎处处为常数（在小球中卷积即可），每个小球中两相体积均正。取 $v=0$，在稍大的容许球内比较并消去外环周长，得到
$$
\mu(B_t)\le V'(t)+\Lambda V(t),\qquad
P(E\cap B_t)\le\mu(B_t)+V'(t)
$$
对几乎每个 $t$ 成立。第二式用 (1) 在外面填零。故
$$
V(t)^{m/n}\le C_n(2V'(t)+\Lambda V(t)).
$$
因 $V^{1/n}\le\omega_n^{1/n}t$，在 $\Lambda t$ 足够小时吸收最后一项，得 $(V^{1/n})'\ge c_n$。从正半径积分再令下限趋零。补集有同样比较性质。上界直接由 $V'(t)\le n\omega_n t^m$ 得到，并由内逼近推广到所有小半径。

周长下界只需 $L^1$ Poincaré。对光滑 $u$，沿 $B=B_{r/2}(x)$ 内连接两点的线段积分，把线段参数分成两半，每半固定一个端点并对另一端换元，雅可比逆至多 $2^n$。因此
$\int_{B\times B}|u(y)-u(z)|\,dy\,dz\le C_n r|B|\int_B|\nabla u|$。
对卷积后的 $\chi_E$ 使用并令卷积尺度趋零，右边至多 $C_n r|B|\mu(B_r)$。左边是两相在 $B$ 中体积乘积的两倍。综上，在容许的小尺度上一致有
$$
\min(|E\cap B_r|,|B_r\setminus E|)\ge c r^n,\qquad
c r^m\le\mu(B_r)\le C r^m .
\tag{2}
$$

## 2. 约化点处的半空间极限和单位密度

固定 $x\in S_*$，记平均极限为 $v$，取任意 $r_j\downarrow0$。记 $E_j=(E-x)/r_j$，$\mu_j(B)=r_j^{-m}\mu(x+r_j B)$，$\sigma_j(y)=\sigma(x+r_j y)$。对固定 $R$，
$$
\int_{B_R}|\sigma_j-v|^2\,d\mu_j
=2\mu_j(B_R)\left(1-v\cdot\fint_{B_{Rr_j}(x)}\sigma\,d\mu\right)\longrightarrow0.
\tag{3}
$$
这里用到 (2) 的上界。BV 紧性给出子列 $\chi_{E_j}\to\chi_F$ 于局部 $L^1$，$\mu_j\rightharpoonup\lambda$。对测试向量场用 Cauchy–Schwarz 和 (3)，即得
$$
D\chi_F=v\lambda .
$$
垂直于 $v$ 的方向导数都为零，沿 $v$ 的导数是正测度。卷积后函数只依赖 $y\cdot v$ 且单调不减，极限是取值 $0,1$ 的单调剖面。每个以原点为中心的球中两相均有正体积，由 (2) 排除了常数和非零偏移。因此 $F=\{y\cdot v>0\}$（忽略零测集）。沿 $v$ 用 Fubini 算得
$$
D\chi_F=v\,\mathcal H^m\llcorner v^\perp .
$$
与上式比较，$\lambda$ 就是单重平面测度。每个子列的极限相同，且平面测度不给球面质量，故
$$
\lim_{r\downarrow0}\frac{\mu(B_r(x))}{\omega_m r^m}=1 .
\tag{4}
$$
此处不能只由 $L^1$ 收敛宣称周长收敛。关键是 (3) 排除了向量测度中的方向抵消。另由 (2)，若缩放后有支撑点离极限平面固定正距离，在该点的小球中两相均占正比例，矛盾。故支撑局部落入任意薄的平行板中。

微分定理给出 $\mu(S\setminus S_*)=0$。在每个紧含于 $A$ 的局部区域，把该零测集放入 $\mu$ 任意小的开集，用任意小的支撑点中心球做 5 倍球覆盖。由 (2) 下界，覆盖代价至多 $C\sum_i r_i^m\le C'\sum_i\mu(B_i)$，其中 $B_i$ 互不相交。令上界趋零，再可数穷尽，得到 $\mathcal H^m(S\setminus S_*)=0$。此论证不要求先知道相对开性。

## 3. 第一变分只靠分布换元

令 $P=I-\sigma\otimes\sigma$。对支持在一个容许球 $U$ 中的光滑场 $X$，取 $\Phi_t=\mathrm{id}+tX$。对小 $t$，这是保向微分同胚。对测试场换元并用 Piola 恒等式，得
$$
D\chi_{\Phi_t E}=(\Phi_t)_\#[(\operatorname{cof}D\Phi_t)\sigma\,\mu],
\quad \operatorname{cof}M=(\det M)M^{-T}.
$$
具体地，$\det D\Phi\,(\operatorname{div}Y)\circ\Phi
=\operatorname{div}[(\operatorname{cof}D\Phi)^T(Y\circ\Phi)]$，展开行列式后含二阶混合偏导的项成对抵消。由于映射单射，推前时没有抵消。展开余子式并对模长求导得到
$$
\left.\frac{d}{dt}\right|_0 P(\Phi_t E;U)=\int P:DX\,d\mu .
$$
对称差项也需要证明。取 $u_\epsilon=\chi_E*\rho_\epsilon$，对 $u_\epsilon(\Phi_s y)$ 沿 $s$ 积分，再令 $z=\Phi_s y$。有 $\det D\Phi_s^{-1}=1+O(|s|)$ 且 $|X(\Phi_s^{-1}z)|\le(1+C|s|)|X(z)|$。所以
$$
\int|u_\epsilon\circ\Phi_t-u_\epsilon|
\le |t|(1+C|t|)\int |X|\,|\nabla u_\epsilon| .
$$
右侧积分的上极限不超过 $\int |X|\,d\mu$，因为 $|\nabla u_\epsilon|\le\mu*\rho_\epsilon$。左边取极限为 $|E\triangle\Phi_t^{-1}E|$，再换元只多 $1+O(|t|)$ 因子。极小性对正负 $t$ 给出
$$
\left|\int P:DX\,d\mu\right|\le\Lambda\int |X|\,d\mu .
\tag{5}
$$
光滑逼近可推广到 $C_c^1$。全程没有使用可求长性、光滑曲率或面积公式。放大半径 $R$ 后，(5) 的系数变为 $\kappa=\Lambda R$。

## 4. 只为仿射高度证明平均值不等式

在缩放后的内球上仍记测度为 $\mu$。取 $z\in S$，仿射函数 $f$ 在所用球内的支撑上满足 $0\le f\le M$，写 $b=\nabla f$。令 $y=x-z$，$t=|y|$，$\phi(t)=\eta(t/r)$，其中光滑 $\eta$ 在零附近为一，非增，取值于 $[0,1]$，支撑紧含于 $[0,1)$。令
$$
\psi(t)=\int_t^\infty s\phi(s)\,ds,\qquad X=f\phi y+\psi b .
$$
因为 $\psi'=-t\phi$ 且 $P$ 对称，两个含 $b\cdot Py$ 的项抵消。又因 $P$ 是秩 $m$ 的正交投影，
$$
P:DX=f\left(m\phi+\frac{\phi'}{t}|Py|^2\right)
\ge f(m\phi+t\phi').
$$
只要求 $f$ 在支撑上非负，这对 $1\pm x_n/\epsilon$ 至关重要。由 (5) 和 (2)，
$$
\frac d{dr}\left[r^{-m}\int f\,\eta(t/r)\,d\mu\right]
=-r^{-m-1}\int f(m\phi+t\phi')\,d\mu
\ge-C\kappa(M+r|b|).
$$
先从 $s$ 积分到 $r$，再用光滑截断从内部逼近开球。若 $z\in S_*$，令 $s\downarrow0$，用 (4) 得
$$
f(z)\le\frac1{\omega_m r^m}\int_{B_r(z)}f\,d\mu
+C\kappa(Mr+r^2|b|).
\tag{6}
$$
若 $z\in S$，用稠密的 $S_*$ 中的 $z_i\to z$，取半径 $r_i=r-|z_i-z|$，所得球包含于 $B_r(z)$，由非负性直接过渡到 (6)。因此无需把所有支撑点的密度都假定为一。取 $f=1$ 只给出密度下界。这个计算对 $m=1,2$ 也适用。

## 5. 另一个不能跳过的单位重数问题

考虑 $B_1$ 内的几乎极小集序列 $E_j$，单位球内的紧包含球均许比较，$0\in S_j$，$S_j\subset\{|x_n|\le\epsilon_j\}$ 在 $B_1$ 内成立，$\epsilon_j\downarrow0$，缩放比较系数 $\kappa_j=o(\epsilon_j)$。这里 $\kappa_j$ 控制周长比较，也控制 (5)。若只知道曲率界，下一段的竞争比较不能自动使用。

薄层上下的两个球冠连通且无周长，故各自的相位为常数。由原点处的两相密度，两边必须异相。取补集调整方向，便有 $E_j\to H=\{x_n>0\}$ 于 $L^1(B_1)$。下面的论证用于任意趋平反例序列，不能将第 2 节固定约化点的结论直接套来。

取子列使 $\mu_j\rightharpoonup\lambda$ 于 $B_1$，下半连续性给出 $\lambda\ge |D\chi_H|$。固定 $0<a<b<1$，极坐标给出 $t_j\in(a,b)$，使 (1) 可用且球面上的相位差积分至多 $2|E_j\triangle H|/(b-a)$（若相位差为零，选任一好半径）。在 $B_{t_j}$ 内换成 $H$，在稍大球中比较，消去外环后
$$
\mu_j(B_a)\le\omega_m b^m+
2|E_j\triangle H|/(b-a)+\kappa_j|B_1|.
$$
取极限，再令 $b\downarrow a$。由于开球满足 $\lambda(B_a)\le\liminf\mu_j(B_a)$，得到 $\lambda(B_a)\le\omega_m a^m$。与下界合并，穷尽 $B_1$ 后有
$$
\mu_j\rightharpoonup\mathcal H^m\llcorner\Pi,\qquad \Pi=\{x_n=0\}.
\tag{7}
$$
仅用薄层和零曲率会允许两张相距很近的平行平面。单位重数正是竞争比较在这里提供的信息。

## 6. 同时得到单值极限和调和方程

在 $S_j$ 上令 $h_j=x_n/\epsilon_j$。由 $|h_j|\le1$，取子列
$$
h_j\mu_j\rightharpoonup g\,\mathcal H^m\llcorner\Pi,\qquad |g|\le1 .
$$
这是有符号测度弱收敛。由 (7) 和支配关系，极限有上述密度。此时还没有把 $h_j$ 当作定义在水平底面上的函数。

若 $p_j\in S_j$、$p_j\to(p,0)$、$h_j(p_j)\to t$，对固定 $B_r((p,0))\Subset B_1$ 同时应用 (6) 于 $1+h_j$ 和 $1-h_j$。误差为 $O(\kappa_j(r+r^2/\epsilon_j))=o(1)$。球心移动也无妨，用内外相差任意小的同心球夹逼正测度 $(1\pm h_j)\mu_j$，极限球面质量为零。于是
$$
1\pm t\le 1\pm\fint_{B'_r(p)}g(q)\,dq ,
\qquad
t=\fint_{B'_r(p)}g(q)\,dq . \tag{8}
$$
常数项在固定半径的极限中恰好相等。不需要质量比误差为 $o(\epsilon_j)$。若先对未归一化的固定高度常数作差再整体除以 $\epsilon_j$，就可能错误引入这一速率要求。

每个内部 $p$ 都有上述点列，由 (7) 的支撑逼近即可。对固定 $p$，选同一条高度收敛子列，(8) 对每个容许 $r$ 都成立，故所有高度聚点相同。记共同值为 $u(p)$。在小邻域固定一个共同半径，平移球平均的连续性给出 $u$ 连续。Lebesgue 微分定理给出 $g=u$ 几乎处处，(8) 遂成为 $u$ 的精确平均值性质。于是 $\Delta u=0$，$u(0)=0$。并且对任意 $\rho<1$，
$$
\sup_{p_j\in S_j\cap B_\rho}
|h_j(p_j)-u(p'_j)|\longrightarrow0. \tag{9}
$$
否则选坏点并取水平位置和高度的收敛子列，即与 (8) 及连续性矛盾。这个步骤排除了消失质量的离群高度。单独的弱收敛没有这层含义。

## 7. 从一次改善到局部图像

取 $0<\gamma<1/2$。有界调和函数的内估计给出 $|Du(0)|\le C_m$，且在小球内 $|u(p)-Du(0)\cdot p|\le C_m |p|^2$。固定 $\theta\in(0,1/8)$ 使 $C_m\theta^2\le\theta^{1+\gamma}/4$。由 (9)，大 $j$ 时在 $B_\theta$ 上，支撑到过原点的平面 $x_n=\epsilon_j Du(0)\cdot x'$ 的距离至多 $\epsilon_j\theta^{1+\gamma}$，平面单位法向的改变量至多 $C_m\epsilon_j$。

写成统一引理，存在 $\epsilon_0,\delta>0$，只要球心在支撑上，单位球内支撑落入厚度参数 $\epsilon\le\epsilon_0$ 的板，比较系数 $\kappa\le\delta\epsilon$，就有上述改善。否则取 $\epsilon_0=\delta=1/j$ 的反例，上一段给出矛盾。这里 $\epsilon$ 是半厚度的上界，可以严格大于实际最小值。

回到原集合。由第 2 节，约化点 $x_0$ 的充分小球 $B_{2R}(x_0)$ 中支撑离中心切平面至多 $\epsilon_0 R/4$，并可使 $\Lambda R\le\delta\epsilon_0$。把 $\epsilon_0$ 预先再缩小，使下文的总转角也小。对每个 $y\in S\cap B_{R/2}(x_0)$，以同一初始法向、过 $y$ 的平面在 $B_R(y)$ 启动。令 $r_k=R\theta^k$、$\epsilon_k=\epsilon_0\theta^{k\gamma}$，则
$$
\Lambda r_k\le\delta\epsilon_k,\qquad
|N_{k+1}(y)-N_k(y)|\le C_m\epsilon_k .
$$
法向符号取与前一步相近者。几何级数给出单位极限 $N(y)$，与初始法向 $e_n$ 相差至多 $C\epsilon_0$，尾项至多 $C\epsilon_k$。对 $d=|z-y|<R$，取 $r_{k+1}\le d<r_k$，由板估计与尾项得
$$
|N(y)\cdot(z-y)|\le C\epsilon_0 R^{-\gamma}d^{1+\gamma}
\quad(z\in S). \tag{10}
$$
这一步用的是每个中心的板，不需先假定 $N(y)$ 等于 BV 法向。

在以 $x_0$ 为原点、初始法向为竖直方向的小柱体 $B'_{R/8}\times(-R/8,R/8)$ 中，(10) 给出
$|z_n-y_n|\le C\epsilon_0 |z-y|\le |z-y|/2$。所以投影单射且逆映射 Lipschitz。缩小初始球时由半空间极限、上下球冠连通和无支撑，柱体上下底邻域为相反的常相。每条竖线都必须遇到支撑，否则在线段周围的连通开邻域中相位恒定，矛盾。于是得到单张 Lipschitz 图像 $x_n=w(p)$。

记 $a(p)=-N'(y)/N_n(y)$，$y=(p,w(p))$。由 (10) 和逆投影 Lipschitz 性，
$$
|w(q)-w(p)-a(p)\cdot(q-p)|\le K|q-p|^{1+\gamma}.
$$
因此 $Dw=a$。在半径再减半的底盘，令 $d=|p-q|$，对小 $d$ 取任意单位 $e$ 及 $z=q+de$。将从 $p$ 到 $z$、从 $p$ 到 $q$、从 $q$ 到 $z$ 的三个余项相减，得
$|(a(p)-a(q))\cdot e|\le (2^{1+\gamma}+2)K d^\gamma$。较大距离用有界斜率即可。故 $w\in C^{1,\gamma}$。

图像上下区域各连通、无支撑且相位相反，所以集合局部几乎处处就是图像的一侧。沿竖直方向积分并对水平变量分部积分，算得分布导数是底盘上向量 $( -Dw,1)$ 或其相反数乘 Lebesgue 测度经图像映射的推前。连续单位极向量的球平均收敛到点值。因此整片边界均为约化点，得到相对开性，并确认图像属于约化边界。结合第 2 节的零测性即得所述结论。

**指数说明。** 这条有界第一变分路线的尺度比较实际允许每个固定 $\gamma<1$。展示只需取题目要求的范围，不用把原书 excess 迭代的 $1/2$ 阈值误当成这里调和逼近的障碍。

## 适合 90 分钟的安排

| 时间 | 内容 |
|---|---|
| 0–8 分钟 | 水滴的表面能与体积误差，题设和三项结论。固定体积水滴用于动机，精确约束下需额外的体积修正才能推出题设。 |
| 8–20 分钟 | 讲切球竞争与密度，公开引用 BV 紧性和非尖锐等周不等式。 |
| 20–34 分钟 | 详证 (3) 和 (4)，顺手完成奇异集零测。 |
| 34–47 分钟 | 第一变分，交代对称差估计，展示径向测试场的抵消。 |
| 47–67 分钟 | 用双平面反例引出 (7)，完整讲 (8) 和 (9)。这是展示重点。 |
| 67–83 分钟 | 调和 Taylor 展开、反证量词、迭代、投影与单张图像。 |
| 83–90 分钟 | 为什么没有循环，哪些结论还没在 Lean 中形式化，答疑。 |

## 阅读对照

- [Maggi，定理 21.8 所在页](https://books.google.com/books?id=KvMgAwAAQBAJ&pg=PA282)。[作者公开的书籍节选](https://web.ma.utexas.edu/users/maggi/Maggi_extract.pdf) 可查章节安排。
- [De Philippis、Gasparetto、Schulze，§2，特别是 Proposition 2.3](https://arxiv.org/pdf/2306.02490#page=3)。该文处理更一般的情形。上述仿射径向测试、用切球保证单位重数以及从正负平均直接推出调和性，是本笔记针对余维一周长极小集整理的论证。
- [De Philippis、Maggi，§§2.5–2.6，Lemma 2.8 与 Theorem 2.9](https://arxiv.org/pdf/1402.0549#page=17)。可对照更一般的各向异性情形的密度和紧性论证。
