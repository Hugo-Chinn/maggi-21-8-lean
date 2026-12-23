#set document(title:"上台速查｜Maggi 定理 21.8（定稿）",author:"几何分析学习小组")
#let ink = rgb("#15334a")
#let teal = rgb("#006f6b")
#let orange = rgb("#ad4c19")
#let gray = rgb("#526678")
#let sans = ("Avenir Next","PingFang SC","Heiti SC")
#set page(paper:"a4",margin:(top:23mm,bottom:22mm,x:22mm),
 header:context if counter(page).get().first()>1 {
   text(font:sans,size:8.8pt,fill:teal)[几何分析　/　水滴与正则性 #h(1fr) MAGGI　21.8 　 · 　 SEMINAR NOTES]
   v(2pt);line(length:100%,stroke:0.45pt+rgb("#bfd6d6"))
 },
 footer:context if counter(page).get().first()>1 {
  text(font:sans,size:9pt,fill:gray)[有限周长集　·　局部正则性 #h(1fr) #counter(page).display("1 / 1",both:true)]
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
#let hand(a,b)=block(width:100%,fill:rgb("#f6f4ef"),inset:(x:10pt,y:8pt),breakable:false)[#set par(leading:.67em)
#text(font:sans,fill:orange,size:9.6pt,weight:"semibold")[台上节奏　·　#a] #v(4pt)
#text(size:11.1pt,fill:ink)[#b]]
#let part(t,title,k)={pagebreak();tag(t);h(1fr);text(font:sans,fill:gray,size:9pt)[#k];heading(level:1,title)}
#let cue(a,b)=block(fill:rgb("#ebf5f3"),stroke:(left:2pt+teal),width:100%,inset:(x:11pt,y:9pt),above:12pt,below:10pt)[#set text(size:11.45pt);#strong(a)　#b]
#let note(body)=block(width:100%,above:10pt,below:7pt)[#set text(size:11.2pt,fill:gray);#tag[讲者提示]　#body]
#let pic(n,t,w:87%)=block(above:10pt,below:10pt)[#align(center)[#image("figures/"+n+".pdf",width:w) #v(2pt) #text(size:9.6pt,fill:gray)[#t]]]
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
#set text(size:12pt)
#set par(leading:.78em)
#show math.equation.where(block:true):set block(above:7pt,below:7pt)
#tag[水滴与正则性　/　MAGGI 21.8　/　定稿] #h(1fr) #text(font:sans,fill:gray,size:9pt)[85 分钟讲解　+　5 分钟答疑]
#heading(level:1)[上台前的一页纸]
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
