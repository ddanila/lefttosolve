# Right-edge trajectories in Kimberling's expulsion array

Let $n=i+t$ be the current row and $f_t$ the current column. A
trajectory is expelled at $f_t=n$ and moves to the absorbing column
zero on the next step. For positive columns, the change of variables
$x_t=4f_t+2$ gives the single formula
$$
  x_{t+1}=2|x_t-(4(i+t)+3)|.
$$
For $f_t<n$ the right-hand side is $8(n-f_t)+2$.
For $f_t>n$ it is $8(f_t-n)-2$.
At equality it is $2$, the transformed absorbing column. The
absolute-value formula is used only up to the absorbing step.

There is an exact characterization of expulsion before the trajectory
visits the left side. Write the initial column as $2i-d$, where
$d$ belongs to $\{1,2,3\}$ and the initial column is positive.
Set $D_t=2(i+t)-f_t$. On the right side the recurrence is
$D_{t+1}=2D_t+3$, hence $D_t=(d+3)2^t-3$ until the first
departure from that side. The first departure occurs at the least
$s\ge0$ for which $(d+3)2^s-s-3\ge i$. The sequence on the
left side of this inequality is strictly increasing, since its
successive difference is $(d+3)2^s-1>0$. Expulsion at that first
departure occurs exactly when
$$
  i=(d+3)2^s-s-3.
$$
Every such initial row with positive initial column therefore satisfies
the fixed-lag conclusion with lag one and threshold $s+1$, by
absorption. Direct recurrence checks at $d=1,2,3$ and $0\le s<10$
agree with the formula. When the departure inequality is strict,
the trajectory continues on the left. For example, the trajectory
starting at row 7, column 13 did not reach the diagonal in the first
10,000 rows checked from initialization. The argument does not give a
uniform expulsion or fixed-lag theorem for trajectories that cross.
