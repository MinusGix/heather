(p)->status=(BUSY);
p->active.count++;
p->notify=done;
p->data=0;
