from pathlib import Path
import collections,re
t=Path(__file__).parent
data=(t/"Dependencies.tsv").read_text().splitlines()
g={w[0]:w[1:] for w in (s.split('\t') for s in data[1:]) if w[0]}
origin='Maggi.Water.theorem21_8_global'
q=collections.deque([origin])
paths={origin:[origin]}
while q:
 i=q.popleft()
 for j in g.get(i,[]):
  if j not in paths:
   paths[j]=paths[i]+[j]; q.append(j)
print('raw',len(g),'reachable',len(paths),data[0])
simple=lambda s:s.removeprefix('Maggi.').removeprefix('Water.')
evidence=['# Lean 主定理实际依赖摘录','', '以 '+origin+' 为起点，在本次由 Lean 提取的项目内声明引用图中做广度优先搜索。箭头由使用者指向所引用的声明。下面每行保留一条最短路径，省略公共命名空间。Dependencies.tsv 保存原始记录。', '', '主定理的公理输出为 '+data[0]+'。','']
for heading,keys in [('定理与局部化','SupMinimizer supPerimeter LocFinitePerimeter local_patch represents_of_sup reduced_iff_local theorem21_8'),('拼接、定向薄层及加权密度','glue_of_haar choose_patch iso_of_gauss tangent_of_translate Represents.upper planes_of_haar single density_one seed_of_mass'),('第一变分及平均值','transport_of_green first_variation probe_div balance_of_variation Balance.mean Balance.means'),('核展开及改善','Means.cancel kernel_estimate moments Means.linear Slab.orient improve Estimates.step'),('图像与例外集','Step.track Track.pair Field.graph Field.reduced Balance.lower Estimates.singular')]:
 evidence += ['## '+heading,'']
 for key in keys.split():
  items=[x for x in paths if x.endswith('.'+key)]
  if not items:
   print('MISSING',key,[x for x in g if key in x][:3]); continue
  assert len(items)==1,items
  path=paths[items[0]]
  evidence.append('- **'+key+'**　'+' → '.join(chr(96)+simple(a)+chr(96) for a in path))
 evidence+=['']
(t/'Lean路径.md').write_text('\n'.join(evidence)+'\n')
