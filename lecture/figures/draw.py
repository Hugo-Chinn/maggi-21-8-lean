from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
import math
def start(n,h=140):
 global c
 c=canvas.Canvas(n+'.pdf',pagesize=(500,h),invariant=1)
 c.setLineCap(1);c.setLineJoin(1)
def finish(): c.showPage();c.save()
ink='#12304a'; sea='#00746f'; gold='#c76628'; water='#c7e9e5'; pale='#edf6f6'; gray='#779399'
def style(k=ink,w=1,d=None):
 c.setLineWidth(w);c.setStrokeColor(HexColor(k));c.setDash(d or [])
def line(x,y,a,b,k=ink,w=1,d=None):
 style(k,w,d); c.line(x,y,a,b)
def dot(x,y,r=3,k=gold):
 c.setFillColor(HexColor(k));c.circle(x,y,r,fill=1,stroke=0)
def ring(x,y,r,k=ink,w=1,d=None):
 style(k,w,d);c.circle(x,y,r)
def label(x,y,t,k=ink,s=12):
 c.setFillColor(HexColor(k)); c.setFont('Times-Italic',s);c.drawCentredString(x,y,t)
def arrow(x,y,a,b,k=ink,w=1.5):
 line(x,y,a,b,k,w);t=math.atan2(b-y,a-x)
 for j in [-1,1]:line(a,b,a-6*math.cos(t+j*.5),b-6*math.sin(t+j*.5),k,w)
def poly(p,k=water):
 f=c.beginPath();f.moveTo(*p[0])
 for q in p[1:]: f.lineTo(*q)
 f.close();c.setFillColor(HexColor(k));c.drawPath(f,fill=1,stroke=0)
def curve(p,k=sea,w=2):
 style(k,w);f=c.beginPath();f.moveTo(*p[0])
 for q in p[1:]:f.lineTo(*q)
 c.drawPath(f)
def band(x,y,a,b,k=pale):
 c.setFillColor(HexColor(k));c.rect(x,y,a,b,fill=1,stroke=0)
# The inset is the same circular arc under a true similarity, not a second, unrelated curve.
start('drop',230)
cx,cy,R=111,111,88
nx=.5; ny=math.sqrt(1-nx*nx)
a,b=cx+R*nx,cy+R*ny
u,w=374,114
small,big=17,90
S=big/small
# Common outer tangents of the inset and the small inspection window.
dist=math.hypot(u-a,w-b)
dx,dy=(u-a)/dist,(w-b)/dist
ct=(small-big)/dist; st=math.sqrt(1-ct*ct)
for sign in [-1,1]:
 ex,ey=ct*dx-sign*st*dy,ct*dy+sign*st*dx
 line(a+small*ex,b+small*ey,u+big*ex,w+big*ey,gray,1,[3,4])
dot(cx,cy,R,water)
c.saveState();path=c.beginPath();path.circle(cx,cy,R);c.clipPath(path,stroke=0)
c.linearGradient(52,192,168,25,[HexColor('#e7f7f7'),HexColor('#c7eae6'),HexColor('#9ed8d4')],[0,.55,1])
c.restoreState()
ring(cx,cy,R,sea,2.2)
style('#ffffff',6);c.arc(42,42,180,180,112,37)
style('#ffffff',3);c.arc(42,42,180,180,158,8)
ring(a,b,small,gold,1.8);dot(a,b,3,gold)
label(a+5,b+24,'p',gold,15);label(cx,cy-7,'E',sea,23)
c.saveState();f=c.beginPath();f.circle(u,w,big);c.clipPath(f,stroke=0)
dot(u-R*S*nx,w-R*S*ny,R*S,water)
ring(u-R*S*nx,w-R*S*ny,R*S,sea,2.5)
line(u-100*ny,w+100*nx,u+100*ny,w-100*nx,gold,1.5,[5,3])
arrow(u,w,u+66*nx,w+66*ny,ink,1.9)
dot(u,w,3.5,gold)
c.setFont('Symbol',16);c.setFillColor(HexColor(ink));c.drawString(u+41,w+51,'ν');label(u-9,w-20,'p',ink,15)
label(u-41,w-35,'E',sea,17)
c.restoreState();ring(u,w,big,ink,1.8)
finish()
start('corner')
for x in (70,327):
 p=[(x,16),(x,117),(x+107,117),(x+107,16)]
 if x==327:p=[(x,16),(x,33),(x+84,117),(x+107,117),(x+107,16)]
 poly(p);curve(p[:-1],sea,2.3)
 if x==70:line(x,33,x+84,117,gold,1.6,[4,3]);label(53,73,'r');label(112,125,'r');label(140,47,'E')
 else:label(392,53,'F');line(x,117,x+84,117,gray,1,[3,3]);line(x,117,x,33,gray,1,[3,3])
arrow(214,68,281,68,gold,2);finish()
start('slab')
for x,e in [(112,21),(388,10)]:
 c.saveState();f=c.beginPath();f.circle(x,70,62);c.clipPath(f,stroke=0)
 p=[(x+i,70+e*(.5*math.sin(i/10)+.24*math.sin(i/5))) for i in range(-64,65)]
 poly(p+[(x+64,0),(x-64,0)]);band(x-64,70-e,128,2*e,'#ffeddc')
 for t in (70-e,70+e):line(x-63,t,x+63,t,gold,1,[4,3])
 curve(p);c.restoreState();ring(x,70,62);dot(x,70);arrow(x,70,x,119);label(x+11,115,'v');label(x,30,'E')
arrow(205,70,292,70,gold);label(227,83,'r',ink,14);arrow(239,87,256,87,ink,1.2);label(269,83,'ar',ink,14)
finish()
start('pairs')
# Air at the starting point b, water at the endpoint a in the wrong-order argument.
ring(121,70,61,ink,1.35)
dot(99,41,20,'#ffead9');dot(143,99,20,water)
for i,j in [(-11,3),(0,0),(11,-4)]:
 arrow(99+i,41+j,143+i,99+j,sea,1.3)
label(49,37,'S',gold,15);label(191,106,'T',sea,15)
label(90,31,'b',ink,12);label(135,109,'a',ink,12)
arrow(209,34,209,107);label(220,102,'v',ink,15)
# Two half-weight sheets separated by exactly e. The lower one is the base plane.
for y in [47,94]:
 line(272,y,458,y,sea,2.3)
 label(364,y+8 if y>50 else y-18,'1/2',sea,15)
label(258,43,'0',ink,14);label(258,90,'e',ink,14)
dot(364,47,3,gold);label(364,56,'p',ink,13)
arrow(440,70.5,440,93,gold,1.6);arrow(440,70.5,440,48,gold,1.6)
label(453,66,'e',gold,16)
finish()
start('kernel')
for x in (119,380):
 line(x-103,25,x+103,25,ink);arrow(x,17,x,119,gray,1)
 for j,shift in enumerate(([0],[0,36])[x==380]):
  p=[(x+i,25+77*max(1-((i-shift)/62)**2,0)**2) for i in range(-102,103)]
  if j==0: poly(p);curve([q for q in p if abs(q[0]-x)<=62])
  else:curve([q for q in p if abs(q[0]-x-shift)<=62],gold,1.8);line(x+36,25,x+36,107,gold,1,[3,2]);label(x+36,113,'p',gold)
 label(x-62,10,'-1/2');label(x+62,10,'1/2');label(x+4,10,'0')
finish()
start('rotate')
for x,s in [(118,0),(380,0.27)]:
 c.saveState();f=c.beginPath();f.circle(x,70,61);c.clipPath(f,stroke=0)
 for t in (-1,1):line(x-66,70-66*s+t*(21 if s==0 else 6),x+66,70+66*s+t*(21 if s==0 else 6),gold,1,[4,3])
 curve([(x+i,70+.27*i+3*math.sin(i/6)) for i in range(-66,67)])
 line(x-66,70-66*s,x+66,70+66*s,ink,1)
 arrow(x,70,x-s*45,115,ink,1.8);dot(x,70);c.restoreState();ring(x,70,61)
arrow(210,70,288,70,gold,2);label(250,81,"v       v'",ink,14);arrow(244,85,255,85,ink,1)
finish()
start('projection')
curve([(x,81+.001*(x-226)**2+8*math.sin(x/45)) for x in range(54,447)])
line(55,22,451,22,ink,1.5)
for x in (95,163,236,305,391):
 y=81+.001*(x-226)**2+8*math.sin(x/45)
 line(x,22,x,y+26,gray,1,[3,3]);dot(x,y);dot(x,22,2,sea)
 if x==236:label(x+12,10,'p');label(x+9,y+6,'y');arrow(x,y,x-41*(.002*(x-226)+8/45*math.cos(x/45)),y+41)
c.setFont('Symbol',15);c.setFillColor(HexColor(ink));c.drawString(457,17,'π');finish()
# Same boundary samples, vertical coordinate only multiplied by 1/e.
start('heights',96)
samples=[(i/16,.57*math.sin(i/4)+.19*i/16) for i in range(-16,17)]
samples += [(.5,-.05),(.5,.29)]
for x,m,top,low in [(117,12,'e','-e'),(389,37,'1','-1')]:
 band(x-85,48-m,170,2*m,'#fff4e6')
 line(x-85,48,x+85,48,gray,.7)
 for sign,txt in [(1,top),(-1,low)]:
  line(x-85,48+m*sign,x+85,48+m*sign,gold,1,[3,3])
  label(x-95,44+m*sign,txt,gold,12)
 line(x+40,48-m,x+40,48+m,gray,.7,[2,2])
 for t,h in samples:
  dot(x+80*t,48+m*h,1.65 if t!=0 else 2.45,sea if t!=0 else gold)
 arrow(x,48,x,90,ink,1.1)
 label(x-10,71,'v' if x<250 else 'h',ink,12)
arrow(226,48,266,48,ink,1.35);label(246,58,'1/e',ink,13)
finish()
