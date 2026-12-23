#set page(paper:"a4",margin:(x:22mm,y:23mm),header:[#text(size:9pt,fill:rgb("246c69"))[几何分析  /  MAGGI 21.8  #h(1fr)  有限周长集与正则性]],footer:context [#text(size:9pt,fill:gray)[学习笔记  ·  原书核对版 #h(1fr) #counter(page).display("1 / 1",both:true) ]])
#set text(font:("Libertinus Serif","Songti SC","Heiti SC"),size:12pt,lang:"zh",fill:rgb("192d40"))
#set par(justify:true,leading:.95em,spacing:1em)
#let head(t)=block(above:19pt,below:9pt)[#text(size:14pt,weight:"bold",fill:rgb("156764"))[#t]]
#let title(t)=block(above:0pt,below:14pt)[#text(size:21pt,weight:"bold")[#t]]
#let boxnote(t)=block(width:100%,inset:11pt,fill:rgb("ebf4f3"),radius:3pt,above:10pt,below:10pt)[#t]
#let src(url,t)=text(fill:rgb("146675"))[#link(url)[#underline[#t]]]
#let RR = math.RR
#title[定理 21.8　约化边界的正则性]
Francesco Maggi，#src("https://books.google.com/books?id=KvMgAwAAQBAJ&pg=PA282")[原书 §21.3，第 282 页]，Cambridge University Press，2012。以下按原页给出中文表述。
#boxnote[
设 $n>=2$，$A subset RR^n$ 为开集，$E$ 是 $A$ 内的 $(Lambda,r_0)$ 周长极小集，并且 $Lambda r_0 <= 1$。则对每个 $gamma in (0,1/2)$，$A inter partial^* E$ 是 $C^(1,gamma)$ 超曲面，且它在 $A inter partial E$ 中相对开，并与 $A inter partial E$ 在 $cal(H)^(n-1)$ 测度意义下等价。
]
因为约化边界包含于边界，最后一项等价于
$ cal(H)^(n-1) ( A inter (partial E without partial^* E)) = 0. $
注记 21.9 讨论 $Lambda=0$ 时的更强指数 $0<gamma<1$。注记 21.10 讨论特定变分问题的进一步提升。二维 $C^(1,1)$ 没有写入定理 21.8。
#head[怎样从定理 26.3 推出上述三条结论]
这是按 #src("https://books.google.com/books?id=Qc2LO2PD10gC&pg=PA354")[第 354 页定理 26.5] 整理的推导。这里引用命题 22.3、定理 26.3 与周长密度下界，省略定理 26.5 额外给出的奇异集判据。
#head[1　从约化边界点出发]
任取 $x in A inter partial^* E$，固定 $0<gamma<1/2$。由命题 22.3，球形 excess $bold(e)(E,x,s)$ 在 $s arrow.r 0$ 时趋于零。利用球形与柱形 excess 的比较，选取足够小的 $r$ 和单位向量 $nu$，使柱体 $C(x,9r,nu)$ 紧含于 $A$，且
$ 9r < r_0, quad bold(e)(x,9r,nu)+Lambda r <= epsilon_6 (n,gamma). $
#head[2　从整片图像得到相对开性]
旋转坐标使 $nu$ 为竖直方向。#src("https://books.google.com/books?id=KvMgAwAAQBAJ&pg=PA351")[第 351 页定理 26.3，式 (26.31)–(26.36)] 保证在较小柱体中，整片边界是一张 $C^(1,gamma)$ 图像，集合在图像一侧。图像上每点均有连续单位法向，故都属于约化边界。这同时给出正则性和相对开性。
#head[3　为何剩余部分的测度为零]
周长测度 $mu=abs(D chi_E)$ 集中在约化边界上。由 §21.4 的密度估计，边界点处充分小的球满足 $mu(B_r) >= c r^(n-1)$。对奇异集在紧子区域中的部分，取任意周长测度小于 $epsilon$ 的开邻域。用中心在该集的任意小球作 $5r$ 覆盖，所选互不相交球的 $sum r_i^(n-1) <= epsilon/c$。让覆盖尺度及 $epsilon$ 趋零，再用紧集穷尽 $A$ 即得结论。
#parbreak()
#v(10pt)
#text(size:10pt,fill:rgb("48667c"))[原书预览已核对第 282、351、352、354 页。第 353 页未开放，本页未复现定理 26.3 本身的证明。]
