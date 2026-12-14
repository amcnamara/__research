"""Score actual ordinary and opposite extensions on the changed stream."""
from check_streamed_acquisition_of_two_demand_kernels import actual
from dense_checks_on_numbered_demand_intervals import columns,checks


if __name__=="__main__":
    g = columns()
    for i,j in ((0,1),(5,6)):
        g[5][i],g[5][j] = g[5][j],g[5][i]
    h = {q:checks(q,gr) for q,gr in g.items()}
    for sign in (0,1):
        actual(h,sign,1,seed=97812+4*sign)
